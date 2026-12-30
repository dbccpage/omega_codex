import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section
namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit

variable {P P' P'' : Type} [Divisors P] [Divisors P'] [Divisors P''] {d d' d'' : ℕ} {X : Model P d} {X' : Model P' d'} {X'' : Model P'' d''} {pull : (P → ℝ) → P' → ℝ}
  {next : (P' → ℝ) → P'' → ℝ}

variable (X X' pull) in
structure Lower where
  isPull : IsPull pull
  change : Change X.k X.F X'.k X'.F
  exp (n : ℕ) : X.E n →+ X'.E n
  x (n φ) : change.hom ((X.chart n).x φ) = (X'.chart n).x (exp n φ)
  val (n φ) : (X'.val n · (exp n φ)) = pull (X.val n · φ)
  sec (Y : X'.Over) {D : P → ℝ} {s : Y.Ring} : s ∈ (Over.mk (X := X) Y.K Y.F (change.trans Y.change)).all.sec D → s ∈ Y.all.sec (pull D)

abbrev Lower.under (f : X.Lower X' pull) (Y : X'.Over) : X.Over := ⟨Y.K, Y.F, f.change.trans Y.change⟩

abbrev Hom.lower (f : X.Hom X' pull) : X.Lower X' pull := ⟨f.isPull, f.change, f.exp, (f.maps · |>.x), f.val, fun Y _ s m => Set.mem_of_eq_of_mem (funext fun n =>
  let ⟨a, e⟩ := UltraPower.mk_surjective late (s n); e.symm.trans ((UltraPower.map_mk (OpHom.id _) a).symm.trans (congrArg _ e))) ((f.same Y).mem_sec m)⟩

def Lower.trans (f : X.Lower X' pull) (g : X'.Lower X'' next) : X.Lower X'' (next <| pull ·) where
  isPull := ⟨fun p => (g.isPull.apply p).elim (fun ⟨q, e⟩ => by simpa only [e] using f.isPull.apply q) fun e => .inr fun _ => e _, (g.isPull.convex <| f.isPull.convex ·)⟩
  change := f.change.trans g.change
  exp n := (g.exp n).comp (f.exp n)
  x n φ := (congrArg g.change.hom (f.x n φ)).trans (g.x n _)
  val n φ := (g.val n _).trans (congrArg next (f.val n φ))
  sec Y _ _ m := g.sec Y (f.sec (g.under Y) m)

end FormsAsCovers.Summit.Model
