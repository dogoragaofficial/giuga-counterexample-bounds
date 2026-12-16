"""Rebuild the PDF, the offline HTML reader and the GitHub reading edition."""
from pathlib import Path
import re
import shutil
import build

P = Path(__file__).resolve().parent
OUT = P.parent
STEM = "Giuga-Prime-Factor-Bounds"


def github_text(source):
    """Adapt Pandoc anchors and math delimiters to GitHub Flavored Markdown."""
    # GitHub rejects operatorname. Both uses here are upright function names.
    source = source.replace(r"\operatorname{lcm}", r"\mathrm{lcm}")
    source = source.replace(r"\operatorname{bits}", r"\mathrm{bits}")
    source = re.sub(r"^# (.*?) \{#([a-z]+)\}$",
                    lambda m: f'<a name="{m[2]}"></a>\n\n# {m[1]}',
                    source, flags=re.M)
    source = re.sub(r"^\$\$(.+)\$\$$",
                    lambda m: "```math\n" + m[1] + "\n```",
                    source, flags=re.M)
    source = re.sub(r"\$([^$\n]+)\$", lambda m: "$`" + m[1] + "`$", source)
    lead = ("[Read the PDF](" + STEM + ".pdf) · "
            "[Lean proof guide](#proofmap) · [Editable source](source/) · "
            "[Offline HTML](" + STEM + ".html) (choose **Download raw file**)\n\n"
            "<details>\n<summary>Contents</summary>\n\n" +
            "\n".join(f"- [{heading}](#{slug})" for heading, slug in build.sections[1:]) +
            "\n\n</details>\n\n")
    source = source.replace("## Abstract\n", lead + "## Abstract\n", 1)
    source = source.replace("Only inclusion matters.",
                            "![Of 94 odd integers, 6 remain, 34 are incompatible and "
                            "54 are excluded by trial division.](sieve.svg)\n\nOnly inclusion matters.")
    return source.rstrip() + "\n"


def sieve(plot):
    colors = {"eligible": "#00675e", "incompatible": "#ad7545", "divisible": "#c5d3d9"}
    rows = ['<svg xmlns="http://www.w3.org/2000/svg" width="784" height="100" '
            'viewBox="0 0 784 100" role="img" aria-labelledby="heading">',
            '<title id="heading">Sieve for the 94 odd integers from 740,001 to 740,187</title>',
            '<rect width="784" height="100" fill="#f3f7f7"/>']
    for i, (n, kind) in enumerate(plot):
        rows.append(f'<rect x="{17+16*(i%47)}" y="{16+19*(i//47)}" width="13" height="15" '
                    f'fill="{colors[kind]}"><title>{n:,} · {kind}</title></rect>')
    for x, kind, label in [(17, "eligible", "6 survivors"), (267, "incompatible", "34 incompatible"),
                           (505, "divisible", "54 removed by trial division")]:
        rows.append(f'<rect x="{x}" y="67" width="12" height="12" fill="{colors[kind]}"/>')
        rows.append(f'<text x="{x+20}" y="79" font-family="sans-serif" font-size="16" '
                    f'fill="#243f52">{label}</text>')
    return "\n".join(rows + ["</svg>", ""])


if __name__ == "__main__":
    build.pdf()
    import reader
    for ext in (".pdf", ".html"):
        shutil.copyfile(P / ("Giuga" + ext), OUT / (STEM + ext))
    (OUT / "README.md").write_text(github_text(build.src), encoding="utf-8", newline="\n")
    (OUT / "sieve.svg").write_text(sieve(reader.plot), encoding="utf-8", newline="\n")
