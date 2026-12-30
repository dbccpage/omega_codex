import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.TameSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.TranslatedInterior

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Bridge Set Tests.Filtration
open Grand.Variety (ev od)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N ν : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex}

namespace Join
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]

def Short.Stable (y : X.self.Fn →+* Module.End R V) (F : Deg H → Submodule R V) : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ X.self.secs ↑(b - a) → F a ≤ (F b).comap (y s)

variable (X₁ X) in
structure Short.Slower where
  hom : X₁.self.Fn →ₒ X.self.Fn
  mem {D s} : s ∈ X₁.self.all.sec D → hom (X₁.self.fn s) ∈ X.self.secs D

variable (f : Short.Slower X X₁) (ν) {y : X.self.Fn →+* Module.End R V} {F K : Deg H → Submodule R V}

abbrev Short.Slower.copies (h : Short.Stable y F) : Lattice H ((onColumns (Fin ν) y).comp f.hom.toRingHom) :=
  ⟨fun a => .pi univ fun _ => F a, fun _ _ _ m _ k i j => h (f.mem (value_mem m)) (k i j)⟩

abbrev Short.Slower.side (h : Short.Stable y F) (k : Short.Stable y K) : Side X₁ H R := ⟨_, f.copies ν h, f.copies ν h ⊓ f.copies ν k⟩
end Join

namespace Middle
variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool}
  {E : Scene c X N far} {T : ℚ} {m : ℝ≥0} {D : Input E T m}

variable (E X₁ H) in
structure Scene.Over extends Join.Short.Slower X X₁ where
  deg (q) : Deg H →ₗ[ℝ] (E.L q).G
  deg_eq (q a) : (E.ρ q).deg (deg q a) = a
  val (q) ⦃a : Deg H⦄ ⦃s⦄ : s ∈ X.self.secs a → ∃ y ∈ (E.L q).𝒜 (deg q a), (E.ρ q).val y = ev s
  (h ω ray : E.I × ℕ → Deg H)
  h_eq (q) : deg q (h q) = (E.L q).h
  ω_eq (q) : deg q (ω q) = E.ω q
  reads (q) : ∀ t ≥ (0 : ℝ), E.ψ q (deg q (t • h q)) = deg q (t • (ω q + ray q))
  nef (q) : IsConvex (h q).1 ∧ IsConvex (ω q).1 ∧ IsConvex (ray q).1

namespace Input
variable (S : D.Sheet) (O : E.Over X₁ H) (𝓑 : Set E.β)

variable (D) in
structure IsGrid (level : E.β → ℚ) (r : ℕ) (θ : ℝ) (Λ : ℝ≥0) : Prop where
  base : ∀ b ∈ 𝓑, ∀ q, E.base b q = O.deg q ((level b : ℝ) • O.ray q)
  le : ∀ b ∈ 𝓑, level b ≤ 2 * r + 3
  dense : ∀ t ∈ Icc (1 / 16 : ℝ) (2 * r + 5 / 2), ∃ b ∈ 𝓑, (level b : ℝ) ∈ Icc t (t + θ)
  rank : ∀ a ∈ 𝓑, ∀ b ∈ 𝓑, level a ≤ level b → (D.rank b : ℝ) ≤ D.rank a + Λ * (level b - level a)

namespace Sheet

structure IsShort (M : Formal (Bridge.Terms E.f) S.k) (ν : ℕ) (a w τ : ℚ) (δ : ℝ) (K : ℝ≥0) (x : Row _ S.k M.Ω) : Prop where
  good : E.terms.Good {x}
  formed : Formed E.S (range D.row) _ (S.U · x.src)
  out : ∃ κ ≤ K, x.deg = a ∧ M.e = 0 ∧ ∀ b, ∀ t ∈ Icc w τ, letI U := S.top ⟨0, {x}, ∅⟩ (t + a) b
    ν * gap E.T.𝒰 (fun q => ((S.carrier q).lat x.src).row (degree E.ω E.base t b q)) ⊥ = κ * D.rank b * .ofReal (t ^ (2 * frank n - 2)) ∧
    gap E.T.𝒰 U (S.top M (t + a) b) = 0 ∧ ν * gap E.T.𝒰 (S.top M (t + a) b) (U ⊔ S.bot M (t + a) b) ≤ .ofReal δ

variable {S} in
theorem Alike.exists_short {M j g a w τ δ K η 𝓐} (h : S.Alike M ν j g a w τ δ K η 𝓐) : ∃ x, S.IsShort M ν a w τ δ K x := h.short.imp fun _ k => ⟨k.1.1, k.1.2, k.2⟩

def restrictedGeneratorSheaf (r : Option (Fin S.k)) (q : E.I × ℕ) : Sub (E.L q).𝒜 (onColumns (Fin S.k) (S.carrier q).fn) :=
  ((D.times q).pi (Fin S.k)).sheaf (E.F q.1).gens sharedSites (E.ρ q) rfl (fun b : 𝓑 => E.base b q) (S.U · r q)

abbrev short {J : Type} (x : Row (Bridge.Terms E.f) S.k J) (e : ℚ) (q : E.I × ℕ) :=
  ((S.restrictedGeneratorSheaf 𝓑 x.src q).twist (((e + x.deg : ℚ) : ℝ) • E.ω q)).map ((S.carrier q).isMap_mat x.q)

abbrev _root_.FormsAsCovers.Summit.Robustness.Middle.Input.onProduct (D : Input E T m) (J : Type) (q) := (onColumns J ((D.times q).act TestsBoundedBy.odd)).comp ev

theorem stable {J q} (A : Sub (E.L q).𝒜 (onColumns J (S.carrier q).fn)) : Join.Short.Stable (D.onProduct J q) fun a => A.row (E.ψ q (O.deg q a)) := fun a b _ m =>
  let ⟨_, i, e⟩ := O.val q m
  let ⟨_, j, f⟩ := E.regrades q (map_sub (O.deg q) b a ▸ i)
  (A.stable j).trans_eq (congrArg (fun s => Submodule.comap (onColumns J ((D.times q).act TestsBoundedBy.odd) s) _) (f.trans e))

abbrev side (M : Formal (Bridge.Terms E.f) S.k) (x : Row (Bridge.Terms E.f) S.k M.Ω) (ν : ℕ) (q : E.I × ℕ) : Join.Side X₁ H (E.R q) :=
  O.side ν (S.stable O (S.short 𝓑 x M.e q)) (S.stable O ((S.carrier q).bot (E.ω q) M))

theorem _root_.FormsAsCovers.Summit.Robustness.Carrier.row_one {G B 𝒮 Λ F J : Type} [Fintype J] [AddCommGroup G] [Module ℝ G] [Ring B] [SetLike 𝒮 B] {𝒜 : G → 𝒮} [Ring Λ] [Ring F] {k}
    (C : Carrier 𝒜 Λ F k) (ω g : G) (x : Row F k J) (e A) : (C.top ω ⟨e, {x}, A⟩).row g = ((C.lat x.src).row (g - ((e + x.deg : ℚ) : ℝ) • ω)).map (C.mat x.q) := by
  simp only [Carrier.span, Sub.sum_row, iSup_singleton, Sub.map_row, Sub.twist_row]

theorem sublattice_le_lattice (q r) : S.restrictedGeneratorSheaf 𝓑 r q ≤ (S.carrier q).lat r := fun _ => iSup_le fun b => le_iSup_of_le b.1 le_rfl

theorem short_le {J} [Fintype J] (x : Row _ S.k J) (e A q g) : (S.short 𝓑 x e q).row g ≤ ((S.carrier q).top (E.ω q) ⟨e, {x}, A⟩).row g :=
  (Submodule.map_mono (S.sublattice_le_lattice 𝓑 q x.src _)).trans ((S.carrier q).row_one _ g x e A).ge

variable {S 𝓑} (h : S.IsBuilt) {b : E.β}
include h

theorem IsBuilt.len_lat (r t b) : gap E.T.𝒰 (fun q => ((S.carrier q).lat r).row (degree E.ω E.base t b q)) ⊥ =
    E.T.len (S.U b r) (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ (2 * frank n - 2)) := by obtain ⟨B⟩ := h; exact B.len_lat r t b

theorem IsBuilt.gap_sublattice_eq_zero (m : b ∈ 𝓑) (r t) :
    gap E.T.𝒰 (fun q => ((S.carrier q).lat r).row (degree E.ω E.base t b q)) (fun q => (S.restrictedGeneratorSheaf 𝓑 r q).row (degree E.ω E.base t b q)) = 0 := by
  obtain neg | pos := le_or_gt t 0
  · refine bot_unique ((gap_mono le_rfl bot_le).trans_eq ((h.len_lat r t b).trans ?_))
    rw [max_eq_right (mod_cast neg), zero_pow (NeZero.ne _)]; simp
  classical
  obtain ⟨B⟩ := h
  rw [gap_eq E.gauge]
  exact bot_unique ((E.T.G.anti_right (E.T.lim_mono fun q => le_iSup_of_le (⟨b, m⟩ : 𝓑) (Times.prod_mono _ (B.rows.low pos b q)) |>.trans' (by
    simp only [Realises.lat, LevelIndexing.row, (B.eq b).2.2.1]; rfl))).trans (B.rows.same_lat E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) r t b).2.le)

omit h in
theorem degree_sub (t a : ℚ) (b q) : degree E.ω E.base t b q - (a : ℝ) • E.ω q = degree E.ω E.base (t - a) b q := by simp only [degree, Rat.cast_sub, sub_smul, add_sub_right_comm]

theorem IsBuilt.near_short (m : b ∈ 𝓑) {J} [Fintype J] (x : Row _ S.k J) (e t) :
    gap E.T.𝒰 (S.top ⟨e, {x}, ∅⟩ t b) (fun q => (S.short 𝓑 x e q).row (degree E.ω E.base t b q)) = 0 := by
  refine bot_unique (le_trans (Filter.limsup_le_limsup (.of_forall fun q => ?_)) (h.gap_sublattice_eq_zero m x.src (t - (e + x.deg))).le)
  refine ((QuaternionForms.Gauge.mono_left _ ((S.carrier q).row_one _ _ x e ∅).le).trans (QuaternionForms.Gauge.map_le _ ((S.carrier q).mat x.q) ..)).trans_eq ?_
  rw [Sub.twist_row, degree_sub]

end Sheet
end Input
end Middle
end FormsAsCovers.Summit.Robustness
