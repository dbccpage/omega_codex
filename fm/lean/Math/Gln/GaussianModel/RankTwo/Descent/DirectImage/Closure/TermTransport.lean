import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.SiteTransport
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.IsomorphismInvariance
import Gln.GaussianModel.MaassForms.Variety.Degree.Boxes

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv Image
variable {Ω k k' : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {S : GenericSurface Ω}
  {f : SitedFieldEmbedding S.const.lin k} {f' : SitedFieldEmbedding S.const.lin k'} {Y : Presented k S} {P : k.Sub Unit → Ω.Sub Unit → ℝ → Prop} {X : Sys (Fun k)} {T T₀ : Set Site}
  {x : Galois.Point k k'} {a e : ℝ} {𝒱 𝒲 : Finset (Sys Ω × ℝ × ℝ)} {ι : Type} [Finite ι]
set_option linter.unusedSectionVars false

namespace Image

theorem kernel_le_iff {L : Lin} [Sited L] {N A : L.Sub Unit} : (sys N A).kernel ≤ (sys N A).source ↔ A ≤ N := by
  obtain ⟨g, n, a⟩ := Sys.exists_perm N A; simp [n, a]

theorem point_sys (x : Galois.Point k k') (N A) : Fun.sys x (sys N A) = sys (Fun.point x N) (Fun.point x A) := Sys.map_sys _ trivial trivial
theorem point_const (x : Galois.Point k k') (J : k.Sub ι) : Fun.point x (Fun.const k J) = Fun.const k' (x J) := by simp

theorem point_fn (c : x.comp f.toPoint = f'.toPoint) (A : Ω.Sub ι) : Fun.point x (fn S f A) = fn S f' A := by
  obtain ⟨a, _, e⟩ := exists_ultralimit_eq (S.toFun A)
  simp only [fn, ← e, SitedFieldEmbedding.uprod_ultralimit, Galois.Point.uprod_ultralimit]
  exact congr(ulim _ fun n => $c (a n))

theorem rank_point (x : Galois.Point k k') (l : X.kernel ≤ X.source) : (Fun.sys x X).rank = X.rank := by
  rw [← X.sys_source, point_sys, Sys.rank_sys, Sys.rank_sys, excess_of_ge₂ l, excess_of_ge₂ ((Fun.point x).mono l)]; simp

theorem relImage_of_indep {L : Lin} [Tensor L] {R} {W W' Z : L.Sub Unit} (i : GraphIso R ⊥ W ⊥ W') (o : Indep R Z) : R.relImage Z = W' ⊓ Z := by
  have ⟨a, b⟩ : Indep W Z ∧ Indep W' Z := by rw [← i.source, ← i.target]; constructor <;> sites
  refine (eq_of_le_of_rk_le (fun y m => ?_) ?_).symm
  · obtain ⟨x, r, z⟩ := mem_map_snd.1 ((map_inf_pow o .snd).ge (by simpa [i.target] using m))
    exact mem_relImage.2 ⟨x, mem_pow.1 z (.inl ()), r⟩
  · simp [i.rk_relImage, a.symm.rk_inf, b.rk_inf, mul_comm, show rk W = rk W' by simpa using i.rk_sub]

end Image

private theorem avoids {L L' : Lin} [Sited L] [Sited L'] {u} {X : L.Sub ι} (σ : SitedFieldEmbedding L L') : Sites.Avoids u X → Sites.Avoids u (σ X) :=
  fun ⟨T, n, o⟩ => ⟨T, n, σ.on o⟩

namespace Presented.Copy

theorem kernel_le (C : Y.Copy X T) (l : X.kernel ≤ X.source) : C.𝒜 ≤ Fun.const k (Y.source ⊓ C.G) := kernel_le_iff.1 (by rwa [C.sys])

theorem exists_rebase (C₀ : Y.Copy X Y.sites) (c : T.Countable) (l : Y.sites ⊆ T) : ∃ C₁ : Y.Copy X T, ∀ T₀ ⊇ T, ∀ C : Y.Copy X T₀,
    (∃ g : Perm Site, (∀ s ∈ Y.sites, g s = s) ∧ perm g C₀.G = C.G ∧ perm g C₀.𝒜 = C.𝒜) →
      ∃ g : Perm Site, (∀ s ∈ T, g s = s) ∧ perm g C₁.G = C.G ∧ perm g C₁.𝒜 = C.𝒜 := by
  obtain ⟨h, x, d⟩ := exists_copy Y.countable C₀.countable c C₀.off
  let C₁ := C₀.move h x d
  refine ⟨C₁, fun T₀ s C ⟨g, y, p, q⟩ => ?_⟩
  have z (s) (m : s ∈ Y.sites) : (g * h⁻¹) s = s := (congrArg g (h.symm_apply_eq.2 (x s m).symm)).trans (y s m)
  have := exists_extend_pair (g := 1) (X := C₁.G) (Y := C₁.𝒜) c (z · · |>.symm) l (by sites [C₁.on_G, C₁.off] using [← avoids]) (by sites [C₁.on_𝒜, C₁.off] using [← avoids])
  simp only [C₁, move_G, move_𝒜, perm_mul, perm_inv_perm, p, q, Site.image_of_fix z, Perm.coe_one, Set.image_id] at this
  exact this (by sites [C.on_G, C.off] using [← avoids]) (by sites [C.on_𝒜, C.off] using [← avoids])

section
variable {Y' : Presented k' S} (s : Y.sites ⊆ Y'.sites) (w : Y'.source = x Y.source)

include w in
theorem point_source (C : Y.Copy X T) (l : Y.sites ⊆ T) : Fun.point x (Fun.const k (Y.source ⊓ C.G)) = Fun.const k' (Y'.source ⊓ x C.G) := by
  rw [point_const, x.map_inf_of_indep (On.indep Y.on_source C.on_G (C.off.mono_left l)), w]

def point (C : Y.Copy X T) (l : Y.sites ⊆ T) : Y'.Copy (Fun.sys x X) T :=
  { C with
    G := x C.G, on_G := x.on C.on_G, 𝒜 := Fun.point x C.𝒜, on_𝒜 := (Fun.point x).on (On.mono C.on_𝒜 (Set.union_subset_union_left _ s))
    sys := by rw [← C.point_source w l, ← point_sys, C.sys] }

include s w in
theorem exists_point (C₀ : Y.Copy X Y.sites) (le : X.kernel ≤ X.source) (c : x.comp f.toPoint = f'.toPoint) (u : Y'.unit = Y.unit) {P' : _ → _ → _ → Prop}
    (t : ∀ J A δ, On Y'.sitesᶜ A → P J A δ → P' (x J) A δ) : ∃ C' : Y'.Copy (Fun.sys x X) Y'.sites, ∀ a e 𝒱 𝒲,
      (∀ p ∈ 𝒱, 0 < p.2.2 ∧ (p.1, p.2.1, p.2.2 / 3) ∈ 𝒲) → C₀.Shares f P a (min e (1 / 2)) 𝒲 → C'.Shares f' P' a e 𝒱 := by
  obtain ⟨C₁, conj⟩ := C₀.exists_rebase Y'.countable s
  refine ⟨C₁.point s w s, fun a e 𝒱 𝒲 v h T₀ c₀ l => ?_⟩
  obtain ⟨C, g, h⟩ := h T₀ c₀ (s.trans l)
  refine ⟨C.point s w (s.trans l), (conj T₀ l C g).imp fun g h => ⟨h.1, by simp [point, ← h.2.1], by simp [point, ← h.2.2]⟩, fun τ => ?_⟩
  obtain ⟨O, h⟩ := h τ
  have r := rank_point x le
  have lo := O.firm f' _ (.point c)
  have hi : exc (Fun.const k' (x C.G) ⊓ fn S f' O.N) (fn S f' O.B) ≤ O.ρ := by
    rw [← O.rank, ← point_const, ← point_fn c, ← point_fn c, ← Galois.Point.map_inf_of_indep _ (by sites [C.on_G, O.on_N, O.off] using [← avoids])]
    exact (Fun.point x).excess_spec_le ..
  have un := O.unit.2
  have ⟨e₁, e₂⟩ := And.intro (min_le_left e (1 / 2)) (min_le_right e (1 / 2))
  have pos : 0 ≤ Y.unit / (O.κ * exc O.N O.A * X.rank) := by have := Y.pos; have := O.pos; have := X.rank_nonneg; have := exc_nonneg O.N O.A; positivity
  generalize ρ : exc (Fun.const k' (x C.G) ⊓ fn S f' O.N) (fn S f' O.B) = ρ' at lo hi
  rw [mul_div_right_comm] at lo un
  have three : O.ρ ≤ 3 * ρ' := not_lt.1 fun h => by rcases pos.eq_or_lt with p | p <;> nlinarith
  refine ⟨{ O with
    box := O.box.imp fun _ h => ⟨h.1.mono e₁ e₁, h.2⟩
    tilt i Λ l := (O.tilt i Λ l).trans (by linarith)
    hull X m o Λ l := (O.hull X m o Λ l).trans (by gcongr)
    ρ := ρ', rank := ρ
    unit := by rw [u, r, mul_div_right_comm]; constructor <;> nlinarith
    firm f'' y d := by have := O.firm f'' _ (d.comp (Lowers.point c) le_rfl fun o => x.on o); rw [u, r]; exact le_trans (by linarith) this }, fun p m N A n a b => ?_⟩
  obtain ⟨J, h⟩ := h _ (v p m).2 N A (by sites) (by sites) b
  have q : Fun.point x (Fun.const k (Y.source ⊓ C.G) ⊓ fn S f (O.N ⊓ N)) = Fun.const k' (Y'.source ⊓ x C.G) ⊓ fn S f' (O.N ⊓ N) := by
    rw [Galois.Point.map_inf_of_indep _ (by sites [Y.on_source, C.on_G, C.off, O.on_N, O.off] using [← avoids]), C.point_source w (s.trans l), point_fn c]
  refine ⟨x J, ?_, fun δ d => t _ _ _ (by dsimp; sites [O.on_B, O.off, C.off] using [← avoids]) (h.right δ (le_trans ?_ d)), ?_, ?_⟩ <;> dsimp only [point]
  · rw [← q, ← point_const]; exact (Fun.point x).mono h.le
  · exact mul_le_mul_of_nonneg_right (by nlinarith [(v p m).1]) (exc_nonneg ..)
  · rw [r, ← point_const, ← point_fn c, ← Galois.Point.map_sup_of_indep _ (by sites [C.on_𝒜, C.off, O.on_A, O.off] using [← avoids])]
    have := X.rank_nonneg
    exact ((Fun.point x).excess_spec_le ..).trans (h.left.trans (by gcongr ?_ * _ * _ * _; exacts [exc_nonneg .., exc_nonneg .., div_le_self (v p m).1.le (by norm_num)]))
  · rw [r, ← q, ← point_const]; exact ((Fun.point x).excess_spec_le ..).trans h.corank

end

theorem exists_basis (C₀ : Y.Copy X Y.sites) (le : X.kernel ≤ X.source) {Y' : Presented k S} {P' : _ → _ → _ → Prop} {R} (s : Y.sites ⊆ Y'.sites)
    (o : On Y'.sites R) (i : GraphIso R ⊥ Y.source ⊥ Y'.source) (u : Y'.unit = Y.unit) (t : ∀ J A δ, On Y'.sitesᶜ A → P J A δ → P' (R.relImage J) A δ) :
    ∃ (X' : _) (C' : Y'.Copy X' Y'.sites), X'.kernel ≤ X'.source ∧ Sys.Turns (Fun.const k).range X X' ∧ ∀ a e 𝒱, C₀.Shares f P a e 𝒱 → C'.Shares f P' a e 𝒱 := by
  obtain ⟨C₁, conj⟩ := C₀.exists_rebase Y'.countable s
  have j : GraphIso (Fun.const k R) ⊥ (Fun.const k Y.source) ⊥ (Fun.const k Y'.source) := by simpa using i.hom (Fun.const k).toHom
  have im {Z} (z : On Y'.sitesᶜ Z) : (Fun.const k R).relImage (Fun.const k Y.source ⊓ Z) = Fun.const k Y'.source ⊓ Z := by
    rw [j.relImage_inf bot_le, j.relImage_source, relImage_of_indep j (by sites using [← avoids]), inf_left_idem]
  obtain ⟨X', x⟩ : ∃ X', Maass.sys (Fun.const k (Y'.source ⊓ C₁.G)) ((Fun.const k R).relImage C₁.𝒜) = X' := ⟨_, rfl⟩
  have im₁ := im (Z := Fun.const k C₁.G) (by sites [C₁.on_G, C₁.off] using [← avoids])
  have le₁ := C₁.kernel_le le
  have mono {A B} (l : A ≤ B) : (Fun.const k R).relImage A ≤ (Fun.const k R).relImage B := by gcongr
  rw [← Hom.map_inf, ← Hom.map_inf] at im₁
  have r : X'.rank = X.rank := by rw [← x, ← im₁, Sys.rank_sys, j.excess_relImage (by simp) bot_le, ← Sys.rank_sys, C₁.sys]
  let new {T} (C : Y.Copy X T) (e : Maass.sys (Fun.const k (Y'.source ⊓ C.G)) ((Fun.const k R).relImage C.𝒜) = X') : Y'.Copy X' T :=
    { C with 𝒜 := (Fun.const k R).relImage C.𝒜, on_𝒜 := by sites [C.on_𝒜] using [← avoids], sys := e }
  refine ⟨X', new C₁ x, x ▸ kernel_le_iff.2 (im₁ ▸ mono le₁), ?_, fun a e 𝒱 h T₀ c₀ l => ?_⟩
  · obtain ⟨Θ, p, l⟩ := exists_turn i
    have q : IsPacking (Fun.const k Θ) := isPacking_iff_iso.2 (by simpa using (isPacking_iff_iso.1 p).hom (Fun.const k).toHom)
    refine ⟨_, _, _, ⟨Θ, trivial, rfl⟩, q, C₁.sys, ?_⟩
    rw [turn_of_le j q (by simpa) (by simp), turn_of_le j q (by simpa) (le₁.trans (by simp)), im₁, x]
  obtain ⟨C, g, h⟩ := h T₀ c₀ (s.trans l)
  obtain ⟨g, fix, p, q⟩ := conj T₀ l C g
  replace q : perm g ((Fun.const k R).relImage C₁.𝒜) = (Fun.const k R).relImage C.𝒜 := by rw [Hom.map_relImage, q, On.fixed ((Fun.const k).on o) fix]
  refine ⟨new C (x ▸ (sys_eq_iff.2 ⟨g, by rw [← SitedFieldEmbedding.map_perm, Hom.map_inf, p, On.fixed Y'.on_source fix], q⟩).symm), ⟨g, fix, p, q⟩, fun τ => ?_⟩
  obtain ⟨O, h⟩ := h τ
  refine ⟨{ O with unit := by rw [u, r]; exact O.unit, firm f' y d := by rw [u, r]; exact O.firm f' y d }, fun p m N A n a b => ?_⟩
  obtain ⟨J, h⟩ := h p m N A (by sites) (by sites) b
  have e := im (Z := Fun.const k C.G ⊓ fn S f (O.N ⊓ N)) (by sites [C.on_G, C.off, O.on_N, O.off] using [← avoids])
  rw [← inf_assoc, ← inf_assoc, ← Hom.map_inf, ← Hom.map_inf] at e
  have w : Fun.const k (Y.source ⊓ C.G) ⊓ fn S f (O.N ⊓ N) ≤ Fun.const k Y.source := inf_le_of_left_le (by simp)
  refine ⟨R.relImage J, ?_, fun δ d => t _ _ _ (by dsimp; sites [O.on_B, O.off, C.off] using [← avoids]) (h.right δ d), ?_, ?_⟩ <;> dsimp only [new] <;> rw [Hom.map_relImage]
  · exact e ▸ mono h.le
  · grw [r, ← h.left, ← j.excess_relImage (h.le.trans w) bot_le, j.relImage_sup ((C.kernel_le le).trans (by simp)),
      relImage_of_indep (Z := fn S f _) j (by sites [O.on_A, O.off] using [← avoids])]
    exact excess_mono₃ le_rfl (sup_le_sup_left inf_le_right _)
  · rw [r, ← e, j.excess_relImage w bot_le]; exact h.corank

end Presented.Copy
end RankTwoForms.Descent
