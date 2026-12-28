import Mathlib.FieldTheory.Finite.Basic

/-! Integer tests for the octic example. The product certificate for a
prime generator is an identity of integer polynomials of degree at most
fourteen. It suffices to check fifteen distinct arguments. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

namespace OcticData

abbrev Vec := ℤ × ℤ × ℤ × ℤ
abbrev Mat := (ℤ × ℤ) × (ℤ × ℤ)
abbrev Square := Vec × Vec × Vec × Vec

structure Generator where
  root : ℤ
  lift : ℤ
  h : ℕ
  g : List ℤ
  factor : List ℤ
  quotient : List ℤ

structure Table where
  p : ℤ
  gens : List Generator
  units : List (List ℤ)
  R : Square
  C : Mat
  D : Mat
  J : Mat
  T : Mat
  minors : List ℤ
  plus : ℤ
  minus : ℤ
  delta : ℤ

def at509 : Table :=
  ⟨509,
   [⟨45,45173878313,2,[25,0,43,8,21,6,3,1],
     [308861,-83105,582388,-244465,285244,-136136,40109,-19989],
     [678404,-188875,619109,-123557,44158,-19858,-19989]⟩,
    ⟨123,45126559715,1,[-8,7,-14,14,-7,7,-1,1],
     [-1231,-908,-2047,-1734,-994,-844,-139,-117],
     [849,-123,85,-106,-471,-22,-117]⟩,
    ⟨140,45700350851,1,[4,1,13,0,7,0,1,0],
     [-189,-434,200,-653,208,-333,37,-47],
     [-115,-175,134,-239,37,-47,0]⟩,
    ⟨251,30552201999,2,[-15,26,-23,46,-9,22,-1,3],
     [-133457,-238111,-195982,-416139,-69458,-195680,-6125,-26245],
     [158434,9253,-463009,17931,-449690,7870,-78735]⟩],
   [[191,398,483,455],[426,446,63,83],[372,420,461,274]],
   ((298,456,412,64),
    (323,171,213,360),
    (157,454,17,149),
    (271,332,158,145)),
   ((127,471),(168,422)), ((292,52),(88,252)), ((264,45),(389,63)),
   ((437,488),(101,505)), [197,204,93,249,437,159], 153, 506, 212⟩

def at1619 : Table :=
  ⟨1619,
   [⟨32,4328607912290,2,[-15,36,-37,57,-20,24,-3,3],
     [-856329,-1320999,-2207164,-1617345,-1319350,-470973,-207992,-38475],
     [929434,-1001169,-1052435,-2190480,-673518,-508551,-115425]⟩,
    ⟨89,2378022507241,1,[-2,8,0,14,0,7,0,1],
     [120,-2127,1586,-3584,886,-1700,132,-235],
     [-169,474,-1359,622,-1230,132,-235]⟩,
    ⟨312,1097870116,2,[-28,16,-44,31,-21,15,-3,2],
     [-1625929,-1693024,-2829371,-3543963,-1413244,-1761539,-202952,-241923],
     [3900441,1944528,251019,1615447,-2188453,319865,-483846]⟩,
    ⟨495,2286030700987,2,[-25,-2,-53,11,-28,7,-4,1],
     [-1079600,1116826,-2105596,1022189,-1069733,337999,-145821,41142],
     [2215349,-2341950,3540839,-1800951,838999,-310389,41142]⟩],
   [[252,16,1387,1583],[136,1483,1176,443],[152,116,1140,211]],
   ((514,59,116,586),
    (141,1113,658,1547),
    (506,616,317,421),
    (1386,491,1469,365)),
   ((443,449),(779,1567)), ((791,1001),(58,268)), ((410,57),(961,41)),
   ((1492,319),(707,242)), [523,615,1046,1347,1025,1443], 1289, 901, 514⟩

def poly (g : List ℤ) (t : ℤ) : ℤ := g.foldr (fun a x => a+t*x) 0

def f (t : ℤ) : ℤ := poly [11,-31,27,-9,1] t

def defining (t : ℤ) := f (-(t*t))

def productTest (p : ℤ) (a : Generator) : Bool :=
  a.g.length == 8 && a.factor.length == 8 && a.quotient.length == 7 &&
  (List.range 15).all (fun j =>
    let t := (j:ℤ)
    poly a.g t * poly a.factor t == p^a.h + defining t * poly a.quotient t)

def goodLift (p : ℤ) (a : Generator) : Bool :=
  (a.h == 1 || a.h == 2) && a.lift % p == a.root &&
  defining a.lift % p^4 == 0 && poly a.g a.lift % p^a.h == 0

def rootsTest (d : Table) : Bool :=
  let s := d.gens.flatMap (fun a => [a.root % d.p,(-a.root) % d.p])
  s.length == 8 && s.eraseDups.length == 8 && d.gens.all (goodLift d.p)

/-- The ordinary integer representative of a Fermat quotient. -/
def fq (p x : ℤ) : ℤ :=
  ((((x % (p*p)).toNat ^ (p.toNat-1) : ℕ) : ℤ) % (p*p) - 1) / p

def unitRow (d : Table) (c : ℤ) : List ℤ :=
  d.gens.map fun a => fq d.p (c+a.lift*a.lift)

def entry (p : ℤ) (a b : Generator) (r : ℤ) : Bool :=
  let pos := poly a.g b.lift / (if a.root == b.root then p^a.h else 1)
  let neg := poly a.g (-b.lift)
  pos % p != 0 && neg % p != 0 && (fq p pos - fq p neg - a.h*r) % p == 0

def asList (r : Vec) : List ℤ := [r.1,r.2.1,r.2.2.1,r.2.2.2]

def minusRow (d : Table) (a : Generator) (r : Vec) : Bool :=
  (List.zipWith (entry d.p a) d.gens (asList r)).all id

def minusTest (d : Table) : Bool :=
  let (a,b,c,e) := d.R
  d.gens.length == 4 && (List.zipWith (minusRow d) d.gens [a,b,c,e]).all id

def det3 (a b c d e f g h i : ℤ) := a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def plusTest (d : Table) : Bool :=
  [1,2,3].map (unitRow d) == d.units &&
  match d.units with
  | [[a,b,c,_],[e,f,g,_],[h,i,j,_]] =>
    det3 a b c e f g h i j % d.p == d.plus && d.plus % d.p != 0
  | _ => false

def det4 (x y z w : Vec) :=
  let (a,b,c,d) := x
  let (e,f,g,h) := y
  let (i,j,k,l) := z
  let (m,n,r,s) := w
  a*det3 f g h j k l n r s - b*det3 e g h i k l m r s +
  c*det3 e f h i j l m n s - d*det3 e f g i j k m n r

def minorsTest (d : Table) : Bool :=
  let (a,b,c,e) := d.R
  let r : Vec := (1,0,0,0)
  let s : Vec := (0,1,0,0)
  let t : Vec := (0,0,1,0)
  let u : Vec := (0,0,0,1)
  let l := [det4 r a s b,det4 r a t c,det4 r a u e,
    det4 s b t c,det4 s b u e,det4 t c u e]
  det4 a b c e % d.p == d.minus && d.minus % d.p != 0 &&
    l.map (fun x => x % d.p) == d.minors && l.all (fun x => x % d.p != 0)

def action (m : Mat) (v : ℤ × ℤ) : ℤ × ℤ :=
  (m.1.1*v.1+m.1.2*v.2,m.2.1*v.1+m.2.2*v.2)

def reduces (p : ℤ) (v w : ℤ × ℤ) : Bool :=
  (v.1 - w.1) % p == 0 && (v.2 - w.2) % p == 0

def column (d : Table) (a b c e : ℤ × ℤ) : Bool :=
  let u := action d.C a
  let v := action d.D b
  let w := action d.T v
  reduces d.p (u.1+v.1,u.2+v.2) c && reduces d.p (u.1+w.1,u.2+w.2) (action d.J e)

def det2 (m : Mat) := m.1.1*m.2.2-m.1.2*m.2.1

def chartTest (d : Table) : Bool :=
  let (a,b,c,e) := d.R
  let ((x,y),(z,w)) := d.T
  column d (1,a.1) (0,b.1) (0,c.1) (0,e.1) &&
  column d (0,a.2.1) (1,b.2.1) (0,c.2.1) (0,e.2.1) &&
  column d (0,a.2.2.1) (0,b.2.2.1) (1,c.2.2.1) (0,e.2.2.1) &&
  column d (0,a.2.2.2) (0,b.2.2.2) (0,c.2.2.2) (1,e.2.2.2) &&
  [d.C,d.D,d.J,d.T].all (fun m => det2 m % d.p != 0) && y % d.p != 0 &&
  (1-x-w+det2 d.T) % d.p != 0 && ((x-w)^2+4*y*z) % d.p == d.delta &&
  d.delta % d.p != 0

def certificate (d : Table) : Bool :=
  d.gens.all (productTest d.p) && rootsTest d && plusTest d && minusTest d &&
    minorsTest d && chartTest d

end OcticData
end Gross
