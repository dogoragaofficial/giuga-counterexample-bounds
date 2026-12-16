from pathlib import Path
import pypandoc, typst, re, sys
import pymupdf as fitz
P = Path(__file__).parent
def read(n): return (P/n).read_text(encoding="utf-8")
def save(n,s): (P/n).write_text(s,encoding="utf-8",newline="\n")
src=read("Giuga.md")
sections=re.findall(r'^# (.*?) \{#([a-z]+)\}$',src,re.M)
assert len(sections)==29,sections
def conv(fmt):
    opts=['--wrap=none']
    if fmt=='html5': opts+=['--mathml']
    return pypandoc.convert_text(src,fmt,format='markdown-smart',extra_args=opts).replace('\r','')
def pdf():
    t=conv('typst').replace(' sect ',' ∩ ').replace(' in.rev ',' ∋ ')
    assert r'\$\$' not in t
    t=t.replace("    table.hline(),\n","").replace('columns: (33.33%, 33.33%, 33.33%),','columns: (15%,42.5%,42.5%),').replace('parallel x parallel','norm(x)')
    t=re.sub(r'\\\| (.*?) \\\|',r'abs(\1)',t)
    t=t.replace('#h(2em) \\( ', '#h(1.7em) \\( ')
    t=t.replace('∥frac(z a, d)∥','lr(‖frac(z a, d)‖)').replace("∥frac(c V^2 D', N)∥","lr(‖frac(c V^2 D', N)‖)")
    t=t.replace('parallel z epsilon.alt parallel','‖z epsilon.alt‖').replace('parallel tau c \\/ N parallel','‖tau c \\/ N‖')
    t=t.replace('Only inclusion matters.', '#windowplot\n\nOnly inclusion matters.')
    pages=re.split(r'(?m)(?=^= )',t)
    pages=[page.strip() for page in pages if page.strip()]
    assert len(pages)==29,len(pages)
    parts=[]
    for i,chunk in enumerate(pages,1):
        size,lead,space=(13.15,0.75,1.08)
        section=sections[i-1][1]
        if section in ('title','replay','references','certificates','upgrade','quadratic','bands','discounts','sizes','comparison'):
            size,lead,space=(12.35,0.64,0.89)
        if section=='certificates':
            chunk=re.sub(r'columns: \([\d.,% ]+\),', 'columns: (68%,16%,16%),', chunk, count=1)
        before=f'#set text(size:{size}pt)\n#set par(leading:{lead}em,spacing:{space}em)\n'
        if i==1:
            before+='''#show heading.where(level:1): it => block(width:100%,below:12pt)[
  #set par(leading:0.40em)
  #text(font:face,weight:"bold",size:26.4pt,fill:ink)[Prime factors of a possible#linebreak() counterexample to Giuga’s conjecture]
  #v(9pt)
  #line(length:37pt,stroke:2pt+teal)
]
'''
            chunk=chunk.replace("#strong[Mathias Lin] · AI-assisted research manuscript · 16 December 2026","#text(font:sans, size:11pt,fill:slate)[#strong[Mathias Lin]  ·  AI-assisted research manuscript  ·  16 December 2026]")
        if sections[i-1][1]=='arithmetic':
            chunk=chunk.replace('#figure(\n  align(center)[#table(\n    columns: 3,\n    align: (left,right,right,),\n    table.header([Design]', '#figure(\n  align(center)[#show table: set text(size:10.3pt);#table(\n    columns: 3,\n    align: (left,right,right,),\n    table.header([Design]')
        parts.append('#[\n'+before+chunk+'\n]')
    out=read('style.typ')+'\n'+'\n#pagebreak()\n'.join(parts)+'\n'
    save('Giuga.typ',re.sub(r' +$', '', out, flags=re.M))
    try: typst.compile(str(P/'Giuga.typ'),output=str(P/'Giuga.pdf'),root=str(P))
    except typst.TypstError as e:
        print(getattr(e,'diagnostic',str(e)));raise
    doc=fitz.open(P/'Giuga.pdf')
    print(len(doc),'pages',sum(len(p.get_links()) for p in doc),'links',len(doc.get_toc()),'bookmarks')
    for i,p in enumerate(doc):
        b=[b for b in p.get_text('blocks') if b[1]>45 and b[1]<784 and b[6]==0]
        if not b: print('empty',i+1);continue
        print('%2d %3d-%3d %3d-%3d  %s  ...  %s'%(i+1,min(x[0] for x in b),max(x[2] for x in b),min(x[1] for x in b),max(x[3] for x in b),b[0][4][:40].strip(),b[-1][4].strip()[-27:].replace('\n',' ')))
    if len(doc) != len(sections) or [j[2] for j in doc.get_toc() if j[0]==1] != list(range(1, len(sections)+1)):
        raise ValueError('Check pagination and installed fonts before publishing.')
    if 'preview' in sys.argv:
        for i,p in enumerate(doc):
            p.get_pixmap(matrix=fitz.Matrix(1.45,1.45),alpha=False).save(str(P/f'page{i+1:02}.png'))
if __name__=="__main__": pdf()
