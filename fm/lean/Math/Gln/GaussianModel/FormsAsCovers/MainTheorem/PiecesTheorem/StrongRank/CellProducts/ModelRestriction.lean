import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Summand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.Poles

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Weak (spread spread_mem fn_spread)

local notation "I" => ℕ × ℕ × ℕ

variable {B : Ground} {P ρ : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Z Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a b : Deg H} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg H}

variable (Z Y) in
structure CompatibleModelChange where
  c : Change Z.K Z.F Y.K Y.F
  same (s : X.F) : c.hom (Z.change.hom s) = Y.change.hom s

namespace CompatibleModelChange
variable (u : CompatibleModelChange Z Y)

variable (Y) in
def root : CompatibleModelChange X.self Y := ⟨Y.change, fun _ => rfl⟩

abbrev j : Z.C →ₒ Y.C := (Weak.eachTerm (Weak.eachTerm u.c)).j

theorem joins {s : I → Z.Ring} (k : Joins a b s) : Joins a b (spread u.c <| s ·) := ⟨k.1, k.2, (spread_mem u.c u.same <| k.3 ·)⟩

theorem norm_seq (s : I → Z.Ring) : ‖Y.seq (spread u.c <| s ·)‖ = ‖Z.seq s‖ :=
  tendsto_nhds_unique (tendsto_mk₃ fun q => Y.fn (spread u.c (s q))) (by simpa only [fn_spread, OpHom.rank_map] using! tendsto_mk₃ fun q => Z.fn (s q))

theorem isUnit {s : I → Z.Ring} (k : IsUnit (Z.seq s)) : IsUnit (Y.seq (spread u.c <| s ·)) := isUnit_iff_rank.2 ((u.norm_seq s).trans (isUnit_iff_rank.1 k))

theorem one : (spread u.c <| (1 : I → Z.Ring) ·) = 1 := funext fun _ => map_one _

end CompatibleModelChange

def map₃ {K L : Type} [OpField K] [OpField L] (j : K →ₒ L) := UltraPower.map late (UltraPower.map late (UltraPower.map late j))

theorem map₃_mk {K L : Type} [OpField K] [OpField L] (j : K →ₒ L) (x : I → K) : map₃ j (mk₃ x) = mk₃ (j <| x ·) :=
  (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))))

namespace Inner
variable (R : Inner Y H A) (u : CompatibleModelChange Z Y) {h : B.SplitsAt tripleUltrafilter}

abbrev under : Inner Z H A where
  n := R.n
  act a b s := R.act a b (spread u.c <| s ·)
  add {a b s t} p q := (congrArg (R.act a b) (funext fun i => (spread u.c).map_add (s i) (t i))).trans (R.add (u.joins p) (u.joins q))
  mul p q := (R.mul (u.joins p) (u.joins q)).trans (congrArg _ (funext fun _ => (map_mul ..).symm))
  null p z := R.null (u.joins p) (norm_eq_zero.1 ((u.norm_seq _).trans (norm_eq_zero.2 z)))
  isLocal p := R.isLocal (u.joins p)
  site := R.site; range_site := R.range_site
  smul p x y := (congrArg _ (funext₂ fun _ _ => (UltraPower.map late u.c.hom).map_smul' ..)).trans (R.smul (u.joins p) x y)
  C := R.C; field := R.field; j := R.j.comp (map₃ u.j); κ := R.κ; κ_mem := R.κ_mem
  const c p := (congrArg _ (funext₂ fun q n => (Weak.eachTerm u.c).const (c q n))).trans ((R.const (fun q n => (Weak.eachTerm u.c).j (c q n)) p).trans (congrArg₂ (fun x s => R.κ (R.j x) • R.act _ _ s)
    ((congrArg (QuaternionForms.move R.site) ((map₃_mk u.j _).trans (congrArg mk₃ (funext fun _ => UltraPower.map_mk ..)))).symm.trans (map_move _ (map₃ u.j) (map_smul _) _).symm) u.one.symm))
  own := R.own; room := R.room
  one i j p := u.one ▸ R.one i j p
  group := R.group
  fixed p := R.fixed (u.joins p)

theorem under_one : (R.under u).act a b 1 = R.act a b 1 := congrArg _ u.one

variable {R}

theorem IsThick.under (k : R.IsThick) : (R.under u).IsThick := fun c e ε p => (k c e ε p).mono fun _ k m a b s x y j unit => by
  rw [under_one, under_one]; exact k m a b _ x y (u.joins j) (u.isUnit unit)

def Poles.under (p : R.Poles h) : (R.under u).Poles h where
  Mem g y := y.1 ∈ Z.all.sec g ∧ ∃ z, p.Mem g z ∧ z.1 = spread u.c y
  one := ⟨Z.all.one le_rfl, 1, p.one, (map_one _).symm⟩
  mul := fun ⟨m, y, k, e⟩ ⟨n, z, l, f⟩ => ⟨by rw [add_comm]; exact Z.all.mul n m, _, p.mul k l, by simp [e, f]⟩
  isConvex k := p.isConvex k.2.choose_spec.1
  sec := And.left
  inv := fun ⟨_, z, k, e⟩ cv => by rw [under_one, under_one]; simpa only [e] using! p.inv k cv

abbrev Folding.under (F : R.Folding deg) : (R.under u).Folding deg := ⟨F.isConvex, F.U, F.V, F.UV, F.VU.trans (Matrix.ext fun i j => congrArg (R.act _ _ · i.2 j.2) (funext fun q => by
  change (1 : Matrix ρ ρ (I → Y.Ring)) i.1 j.1 q = spread u.c ((1 : Matrix ρ ρ (I → Z.Ring)) i.1 j.1 q)
  by_cases e : i.1 = j.1 <;> simp [Matrix.one_apply, e])), F.lies, F.const⟩

theorem Folding.ops_under (F : R.Folding deg) (p : R.Poles h) : (F.under u).ops (p.under u) ⊆ F.ops p := by
  rintro _ (⟨s, rfl⟩ | ⟨i, l, M, ⟨ring, one, g, y, s, ⟨-, z, k, e⟩, j, eq⟩, rfl⟩)
  exacts [.inl ⟨⟨.of fun i j q => spread u.c (s.1 i j q), fun i j q => spread_mem u.c u.same (s.2 i j q)⟩, rfl⟩,
    .inr ⟨i, l, M, ⟨ring, R.under_one u ▸ one, g, z, _, k, u.joins j, e ▸ eq⟩, rfl⟩]

end Inner

end FormsAsCovers.Summit.Prime
