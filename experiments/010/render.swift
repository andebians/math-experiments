// Compile with swiftc render.swift -o render on macOS, then run ./render.
import Foundation
import CoreText
import CoreGraphics

let pages = try String(contentsOfFile:"paper.md", encoding:.utf8).components(separatedBy:"\n---\n")
var rect = CGRect(x:0,y:0,width:595,height:842)
let url = URL(fileURLWithPath:"paper.pdf")
let pdf = CGContext(url as CFURL,mediaBox:&rect,[kCGPDFContextTitle:"Reconstructing power maps from exponent pairs", kCGPDFContextAuthor:"Math Experiments 010"] as CFDictionary)!
let ink = CGColor(red:0.09,green:0.14,blue:0.21,alpha:1)
let teal = CGColor(red:0.01,green:0.37,blue:0.38,alpha:1)
let pale = CGColor(red:0.93,green:0.965,blue:0.965,alpha:1)
let width:CGFloat = 461
func styled(_ s:String,_ font:String,_ fs:CGFloat,_ color:CGColor)->NSAttributedString {
    let a=NSMutableAttributedString(string:"")
    var bold=false,shift:CGFloat=0
    for part in s.replacingOccurrences(of:"**",with:"§**§").replacingOccurrences(of:"<sup>",with:"§^§").replacingOccurrences(of:"<sub>",with:"§_§").replacingOccurrences(of:"</sup>",with:"§=end§").replacingOccurrences(of:"</sub>",with:"§=end§").components(separatedBy:"§") {
        if part=="**" {bold.toggle();continue}
        if part=="^" {shift=4;continue}
        if part=="_" {shift = -2;continue}
        if part=="=end" {shift=0;continue}
        let face = CTFontCreateWithName((bold ? "Georgia-Bold":font) as CFString,fs*(shift==0 ? 1:0.74),nil)
        let attrs:[NSAttributedString.Key:Any] = [.init(kCTFontAttributeName as String):face,.init(kCTForegroundColorAttributeName as String):color,.init(kCTBaselineOffsetAttributeName as String):shift]
        a.append(NSAttributedString(string:part,attributes:attrs))
    }
    return a
}
func draw(_ a:NSAttributedString,_ x:CGFloat,_ y:CGFloat){
    pdf.textPosition = CGPoint(x:x,y:842-y)
    CTLineDraw(CTLineCreateWithAttributedString(a),pdf)
}
func line(_ y:CGFloat){
    pdf.setFillColor(teal)
    pdf.fill(CGRect(x:67,y:842-y,width:width,height:0.7))
}
for (idx,page) in pages.enumerated(){
  pdf.beginPDFPage(nil)
  draw(styled("MATH EXPERIMENTS     /     010","HelveticaNeue-Bold",8.6,teal),67,40)
  draw(styled("SIMULTANEOUS POWER MAPS","HelveticaNeue-Medium",8.6,ink),398,40)
  line(52);line(784)
  draw(styled("Revised draft 3    /     12 December 2026","HelveticaNeue",9,ink),67,804)
  draw(styled(String(format:"%02d   /   %02d",idx+1,pages.count),"HelveticaNeue-Bold",9,teal),487,804)
  func layout(_ size:CGFloat,_ paint:Bool)->CGFloat {
    var y:CGFloat=70
    for raw in page.split(separator:"\n"){
        var s=String(raw),font="Georgia",fs=size,c=ink,gap:CGFloat=8
        let box=s.hasPrefix("> ")
        if s.hasPrefix("# ") {s=String(s.dropFirst(2));fs=26;font="Georgia-Bold";gap=13}
        else if s.hasPrefix("## ") {s=String(s.dropFirst(3));fs=17;font="Georgia-Bold";gap=13;if y>71 {y+=6}}
        else if s.hasPrefix("### ") {s=String(s.dropFirst(4));fs=9.8;font="HelveticaNeue-Bold";c=teal;gap=14}
        else if box {s=String(s.dropFirst(2));fs=size+0.2;gap=6;c=teal}
        if box && (s.contains("Models") || s.hasPrefix("  ")) {
            font="Menlo"
            fs=10.5
            if s.contains("Models") { s="Order     Models     Pairs     Rejected   Verified" }
        }
        let a=styled(s,font,fs,c)
        let ts=CTTypesetterCreateWithAttributedString(a)
        var start=0
        let step=fs*(fs>16 ? 1.22:1.38)
        while start<a.length {
            let n=CTTypesetterSuggestLineBreak(ts,start,width-(box ? 18:0))
            let l=CTTypesetterCreateLine(ts,CFRangeMake(start,n))
            let len=CTLineGetTypographicBounds(l,nil,nil,nil)-CTLineGetTrailingWhitespaceWidth(l)
            if paint {
                if box {pdf.setFillColor(pale);pdf.fill(CGRect(x:67,y:842-y-step-4,width:width,height:step+6))}
                pdf.textPosition=CGPoint(x:67+(box ? (width-len)/2:0),y:842-y-fs)
                CTLineDraw(l,pdf)
                if len>width+1 {print("overflow",idx,len)}
            }
            start+=n;y+=step
        }
        y+=gap
    }
    return y-6
  }
  var fs:CGFloat=12.0
  while layout(fs,false)>766 && fs>9 {fs-=0.1}
  print(idx+1,fs,layout(fs,true))
  pdf.endPDFPage()
}
pdf.closePDF()
