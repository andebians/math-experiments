# Build the two order-486 groups from left translations.
if LoadPackage("smallgrp")=fail then Error("SmallGrp required"); fi;
IdentifyBase := function(dot)
    local points,act,gens,G,X,Y,rows,cols,id,skip;
    points:=Cartesian(Tuples([0..2],6),[0..1]);
    # Flatten the six ternary digits and the parity bit.
    points:=List(points,p->Concatenation(p[1],[p[2]]));
    if dot then skip:=6; else skip:=4; fi;
    points:=Filtered(points,x->x[skip]=0);
    act:=function(x,y)
        local s,u,v;
        s:=1-2*x[7];
        u:=x[1]*y[3]; v:=x[2]*y[3];
        if dot then u:=u+x[2]*y[4]; v:=0; fi;
        return [(x[1]+y[1]) mod 3,(x[2]+y[2]) mod 3,
                (x[3]+s*y[3]) mod 3,(x[4]+s*y[4]) mod 3,
                (x[5]+s*(y[5]+u)) mod 3,(x[6]+s*(y[6]+v)) mod 3,
                (x[7]+y[7]) mod 2];
    end;
    gens:=List(Filtered(IdentityMat(7),x->x[skip]=0),x->PermList(List(points,y->PositionSorted(points,act(x,y)))));
    G:=Group(gens);
    if Size(G)<>486 or Exponent(G)<>6 then Error("bad group");fi;
    id:=IdGroup(G);
    X:=AsList(ConjugacyClass(G,gens[6]));
    Y:=AsList(SylowSubgroup(G,3));
    rows:=List(X,x->Filtered(Y,y->x*y=y*x));
    cols:=Collected(List(Y,y->Number(X,x->x*y=y*x)));
    if Length(X)<>27 or Set(List(rows,Length))<>[9] or
       cols<>[[0,218],[9,24],[27,1]] then Error("bad degrees"); fi;
    Print(id," distinct active rows ",Length(Set(rows)),"\n");
end;
IdentifyBase(false);
IdentifyBase(true);
QUIT;
