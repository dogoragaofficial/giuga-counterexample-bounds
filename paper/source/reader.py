from build import sections, save, conv
import re
from xml.etree import ElementTree as ET
title=sections[0][0]
body=conv('html5')
assert not re.search(r'<span class="math',body)
def tablewrap(match):
    table=re.sub(r'<colgroup>.*?</colgroup>','',match[0],flags=re.S)
    return '<div class="table" tabindex="0">'+table+'</div>'
body=re.sub(r'<table>.*?</table>',tablewrap,body,flags=re.S)
body=re.sub(r'<p>(<math display="block".*?</math>)</p>',r'<div class="equation" tabindex="0">\1</div>',body)
body=body.replace('<p><strong>Mathias Lin</strong>', '<p class="byline"><strong>Mathias Lin</strong>')
body=body.replace('<h1 id=', '</section>\n<section>\n<h1 id=').replace('</section>\n','',1)+'</section>'
plot=[]
for i in range(94):
    n=740001+2*i
    kind='incompatible' if any((n-1)%p==0 for p in (5,7,13)) else 'divisible' if any(n%p==0 for p in (3,5,7,11,13,19,31,41,67,73,107,127,223,307,499,643,659)) else 'eligible'
    plot.append((n,kind))
assert [n for n,k in plot if k=='eligible']==[740023,740053,740059,740087,740099,740123]
assert sum(k=='incompatible' for n,k in plot)==34
figure='<figure><div class="sieve" aria-hidden="true">'+''.join(f'<i class="{kind}" title="{n:,} · {kind}"></i>' for n,kind in plot)+'</div><figcaption><span><i class="eligible"></i>6 survivors</span><span><i class="incompatible"></i>34 incompatible</span><span><i class="divisible"></i>54 removed by trial division</span></figcaption></figure>'
body=body.replace('<p>Only inclusion matters.',figure+'\n<p>Only inclusion matters.')
toc=["Overview","The question","From sums to primes","The small primes","Omissions and additions","Approximation lemma","Completing the sum","Missing core primes","The six possibilities","Local congruences","Congruence credits","Polynomial bounds","The graph inequality","The contradiction","What Lean checks","First proof · Count","First proof · Product","What changes","Size restrictions","Finite comparisons","Reproducing the proof","Lean proof guide","Worked graph example","Archived checks","Strengthened Lean proof","1,587 factors in an interval","Conditional upper bound","Quotient sieve in Lean","References"]
nums=['','1','2','3','4','5','5.1','6','7','8','8.1','9','10','10.1','11','11.1','11.2','11.3','A','A.1','B','B.1','B.2','B.3','B.4','C','C.1','C.2','']
assert len(sections)==len(nums)==len(toc)
nav=''
for i,((heading,id_),label) in enumerate(zip(sections,toc)):
    if i in (0,3,7,14,18):
        nav+='<div class="group">'+{0:'Introduction',3:'Factor count',7:'Largest prime',14:'Proof comparison',18:'Appendices &amp; sources'}[i]+'</div>'
    nav+=f'<a href="#{id_}"><b>{nums[i]}</b>{label}</a>'
css="""
:root{color-scheme:light;--green:#00675e;--ink:#172e42;--rule:#c7d7d9;--muted:#496477;--paper:#fff;--bg:#f4f8f8;--fog:#eaf5f2}
*{box-sizing:border-box}
html{scroll-padding-top:2rem;-webkit-text-size-adjust:100%}
body{margin:0;color:#1c2933;font:1.19rem/1.61 Georgia,"Iowan Old Style",Cambria,serif;background:var(--paper)}
a,a:visited{color:var(--green);text-decoration:underline;text-decoration-color:#8bbab5;text-underline-offset:.18em;text-decoration-thickness:1px}
a:hover,a:focus-visible{color:#003f39;text-decoration-thickness:2px}
.shell{max-width:1180px;display:grid;grid-template-columns:235px minmax(0,790px);gap:clamp(54px,7vw,100px);padding:0 40px;margin:auto}
main{min-width:0;padding:48px 0 64px}nav,summary,.meta,.byline,figcaption,.back,footer,table{font:1rem/1.45 system-ui,-apple-system,"Segoe UI",sans-serif}
nav{position:sticky;top:0;align-self:start;max-height:100vh;overflow-y:auto;padding:14px 0 24px}
nav .group{font-size:.71rem;text-transform:uppercase;letter-spacing:.115em;color:var(--green);font-weight:750;margin:22px 0 7px}
nav a{display:flex;align-items:baseline;color:var(--muted)!important;text-decoration:none;padding:4px 3px;font-size:.88rem}
nav a:hover,nav a:focus-visible{background:var(--fog);color:var(--green)!important}
nav a b{flex-basis:2.65em;flex-shrink:0;color:var(--green);font-size:.8rem;font-variant-numeric:tabular-nums}
.meta,footer{display:flex;justify-content:space-between;align-items:center;gap:12px;border-bottom:1px solid var(--rule);padding:0 0 14px;color:var(--green);font-size:.73rem;font-weight:700;letter-spacing:.12em;text-transform:uppercase}
.meta span:last-child{color:var(--muted)}section{padding:36px 0 39px;border-bottom:1px solid var(--rule)}
section:first-of-type{padding-top:27px}
h1,h2,strong{color:var(--ink)}h1{margin:0 0 1.15rem;font-size:clamp(1.7rem,3.8vw,2.13rem);line-height:1.15;letter-spacing:-.02em;text-wrap:balance}
#title{font-size:clamp(2.15rem,4.4vw,3rem);line-height:1.1;margin-bottom:26px}
#title:after{display:block;content:'';margin-top:24px;width:62px;border-bottom:3px solid var(--green)}
h2{font:700 1.18rem/1.32 system-ui,-apple-system,"Segoe UI",sans-serif;color:var(--green);margin:1.75em 0 .45em}
.byline{font-size:.94rem;color:var(--muted)}
p{margin:.8em 0}p a{overflow-wrap:anywhere}section p:last-child{margin-bottom:0}
blockquote{border-left:3px solid var(--green);background:var(--fog);margin:1.3em 0;padding:.85em 1.1em}
blockquote p{margin:0}
math{font-family:"Cambria Math","Latin Modern Math","STIX Two Math","STIXGeneral",math;white-space:nowrap;color:var(--ink);font-size:1.02em}
math[display=inline]{max-width:100%;overflow-x:auto;overflow-y:hidden;vertical-align:baseline}
.equation,.table,pre{overflow-x:auto;overscroll-behavior-x:contain;scrollbar-width:thin;margin:1.1em 0}
.equation{padding:9px 3px;font-size:1.06em}.equation math{width:max-content;margin:auto}
.table{padding-bottom:4px}table{border-collapse:collapse;font-variant-numeric:tabular-nums;width:100%;font-size:.95rem;white-space:nowrap}
td,th{padding:.68em .85em;border-bottom:1px solid var(--rule)}thead{background:var(--ink);color:white}thead math{color:white}tbody tr:nth-child(even){background:var(--bg)}
pre,code{font: .85em/1.6 Consolas,"SFMono-Regular",monospace;color:var(--ink);background:var(--bg);overflow-wrap:anywhere}pre{padding:1em;border-left:3px solid var(--rule)}pre code{font-size:1em}
figure{margin:1.3em 0;background:var(--bg);padding:18px}
.sieve{display:grid;grid-template-columns:repeat(47,1fr);gap:3px}
.sieve i{height:13px}figcaption{display:flex;justify-content:space-between;flex-wrap:wrap;font-size:.81rem;gap:.45em;color:var(--muted);margin-top:12px}figcaption i{display:inline-block;width:10px;height:10px;margin-right:6px}
.eligible{background:var(--green)}.divisible{background:#c5d3d9}.incompatible{background:#b1804d}
footer{padding-top:18px;border:0}details{display:none}
@media(max-width:950px){.shell{display:block;max-width:820px;padding:0 24px}.shell>nav{display:none}main{padding-top:23px}details{display:block;border-bottom:1px solid var(--rule)}details nav{position:static;max-height:none;columns:2;padding:4px 0 18px}details nav .group{margin-top:9px;break-after:avoid}summary{cursor:pointer;padding:12px 0;font-weight:650;font-size:.9rem;color:var(--green)}}
@media(max-width:560px){body{font-size:1.065rem;line-height:1.57}.shell{padding:0 18px}section{padding:26px 0}h2{font-size:1.08rem}#title{font-size:2rem}.byline{font-size:.82rem}.meta,footer{font-size:.62rem}.equation{font-size:1.03em}.sieve{gap:2px}.sieve i{height:10px}figure{padding:12px}table{font-size:.85rem}details nav{columns:1}math[display=inline]{font-size:.99em}.equation,.table{mask-image:none}}
@media print{body{font-size:11pt;color:#111}.shell{display:block;padding:0}main{padding:0}nav,details,footer{display:none}section{break-before:page;border:0;padding:0}section:first-of-type{break-before:auto}table{font-size:9pt}h1{font-size:19pt}h2{font-size:12pt}th,thead math{color:#111}.table,.equation,pre{overflow:visible}figure,blockquote,table,.equation{break-inside:avoid}a{text-decoration:none}*{print-color-adjust:exact}}
"""
page=f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><meta name="author" content="Mathias Lin"><meta name="referrer" content="no-referrer"><meta name="description" content="A computer-assisted proof that a composite passing Giuga’s test must have at least 8,146 distinct prime factors and a prime divisor of at least 740,189."><title>{title}</title><style>{css}</style></head>
<body><div class="shell"><nav aria-label="Paper contents">{nav}</nav><main><div class="meta"><span>Number theory</span><span>Formal verification edition</span></div>
<details><summary>Contents</summary><nav aria-label="Paper contents for narrow screens">{nav}</nav></details>
{body}
<footer><a href="#title">Back to the beginning ↑</a><span>16 December 2026</span></footer>
</main></div></body></html>'''
ids=re.findall(r' id="([^"]+)"',page)
assert len(ids)==len(set(ids))
assert not set(re.findall(r'href="#([^"]+)"',page))-set(ids)
assert body.count('<section>')==body.count('</section>')==len(sections)
assert '<script' not in page and ' src=' not in page
eqs=re.findall(r'<math .*?</math>',page,flags=re.S)
for eq in eqs: ET.fromstring(eq)
print('Verified',len(eqs),'MathML expressions,',len(ids),'headings,',body.count('<table>'),'tables and',len(plot),'sieve cells')
save("Giuga.html",page+'\n')
