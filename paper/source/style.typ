#set document(title: "Prime factors of a possible counterexample to Giuga’s conjecture", author: "Mathias Lin", keywords: ("Giuga’s conjecture", "primality", "Lean 4", "number theory"))
#let ink=rgb("#192f43")
#let bodyink=rgb("#1c2933")
#let teal=rgb("#006a63")
#let sea=rgb("#eaf5f2")
#let slate=rgb("#486274")
#let hair=rgb("#bfd1d4")
#let sans="Calibri"
#let face="Libertinus Serif"
#let running=("Formal verification edition","The question","Arithmetic preliminaries","Factor count","Factor count","Factor count","Factor count","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Formal verification","First proof · Factor count","First proof · Largest prime","Prior work","Additional estimates","Additional estimates","Reproducibility","Lean proof guide","Worked example","Archived checks","Strengthened Lean proof","Conditional estimates","Conditional estimates","Quotient sieve in Lean","Bibliography")
#set page(paper:"a4",margin:(x:56pt,top:69pt,bottom:57pt),
 header-ascent:19pt,footer-descent:12pt,
 header:context {
   let p=counter(page).get().first()
   set text(font:sans, size:8.7pt, weight:"bold",tracking:0.6pt)
   text(fill:teal)[NUMBER THEORY]
   h(1fr)
   text(fill:slate)[#upper(running.at(p - 1, default: "Research manuscript"))]
   v(4pt)
   line(length:100%,stroke:0.55pt+hair)
 },
 footer:context {
   let p=counter(page).get().first()
   line(length:100%,stroke:0.55pt+hair)
   v(4pt)
   set text(font:sans, size:9.1pt,fill:slate)
   link(<title>)[Giuga’s conjecture]
   h(9pt)
   text(fill:teal)[·]
   h(9pt)
   [18 December 2026]
   h(1fr)
   text(fill:ink, weight:"bold")[#p]
   h(3pt)
   [ \/ ]
   h(3pt)
   [#counter(page).final().first()]
 })
#set text(font:face,size:11.65pt,lang:"en",fill:bodyink,ligatures:true)
#set par(leading:0.57em,spacing:0.76em,justify:false)
#set heading(numbering:none)
#show heading.where(level:1): it => {
  block(above:0pt,below:18pt,width:100%,sticky:true)[
    #set par(leading:0.48em)
    #text(font:face,size:22.3pt,weight:"bold",fill:ink)[#it.body]
  ]
}
#show heading.where(level:2): it => block(above:18pt,below:9pt,sticky:true)[#text(font:sans,weight:"bold",size:14.5pt,fill:teal)[#it.body]]
#show link: set text(fill:teal)
#show strong: set text(fill:ink)
#show math.equation.where(block:true): set block(above:12pt,below:12pt)
#show math.equation.where(block:true): set text(size:12.4pt,fill:ink)
#show quote.where(block:true): it => block(fill:sea,stroke:(left:2.1pt+teal),inset:(x:13pt,y:11pt),width:100%,above:10pt,below:10pt,breakable:false)[#it.body]
#show raw: set text(font:"DejaVu Sans Mono",size:9.6pt,fill:ink)
#show raw.where(block:true): it => block(inset:(x:11pt,y:8pt),width:100%,fill:rgb("#f1f5f6"),stroke:(left:1.5pt+hair))[#set par(leading:0.45em);#it]
#set figure(gap:0pt)
#show figure: set block(above:10pt,below:10pt)
#set table(inset:(x:8.5pt,y:7pt),align:left+horizon,stroke:(x,y)=>(bottom:0.45pt+hair),fill:(x,y)=>if y==0 {ink} else if calc.even(y){rgb("#f1f6f7")}else{white})
#show table: set text(font:sans,size:11.3pt,fill:ink)
#show table: set par(leading:0.34em)
#show table.cell.where(y:0): set text(fill:white,weight:"bold")
#show table.cell.where(y:0): it => {show math.equation: set text(fill:white); it}
#let windowplot=block(width:100%,inset:(x:12pt,y:10pt),above:9pt,below:9pt,fill:rgb("#f3f7f7"))[
  #set text(font:sans,size:9pt,fill:slate)
  #let col(i) = if (11,26,29,43,49,61).contains(i) {teal} else if (5,7,13).any(p=>calc.rem(740000 + 2*i,p)==0){rgb("#c0986e")} else {rgb("#c5d3d9")}
  #grid(columns: (1fr,)*47, gutter:1.75pt,..range(94).map(i=>rect(fill:col(i),height:9pt,width:100%)))
  #v(5pt)
  #box(fill:teal,width:7pt,height:7pt)  6 survivors #h(1fr) #box(fill:rgb("#c0986e"),width:7pt,height:7pt)  34 incompatible #h(1fr) #box(fill:rgb("#c5d3d9"),width:7pt,height:7pt)  54 removed by trial division
]
