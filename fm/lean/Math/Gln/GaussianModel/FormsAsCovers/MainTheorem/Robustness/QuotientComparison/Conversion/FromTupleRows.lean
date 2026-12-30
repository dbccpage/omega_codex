import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Fractions.ExactSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.AmpleShift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductCover

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Filter Topology Set
open GaussianFoundations.Laurent hiding reach
open Grand.Limit (Divisors)
open Transport (fixed ground)
open RamanujanBound (GrMod)
open Products.Rough (ex dm HasLengths)
open Covers (Cvx)
open Robustness.Exact (off)
open Robustness.Link (kos gauge_le)

variable {P K : Type} [Divisors P] [OpField K] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c e h k v p : Deg H} {s : Y.Ring} {η θ : ℝ}

section

variable {M W : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem one_mem (l : 0 ≤ v.1) (e : a + v = b) : 1 ∈ Y.all.sec ↑(b - a) := Y.all.one (by rwa [← e, add_sub_cancel_left])

theorem map_sectionAction (g : M ⟶ W) (x) : (g.app b).hom (hit M a b s x) = hit W a b s ((g.app a).hom x) := congr($(g.comm _ _ _) x)

theorem coker_onto (g : M ⟶ W) (onto : Function.Surjective (g.app b).hom) : Rk ⊤ (hit W a b s).range ≤ Rk ⊤ (hit M a b s).range := by
  rw [← LinearMap.range_eq_top.2 onto, ← Submodule.map_top, Rk.map_left]
  exact Rk.anti_right (by rintro _ ⟨x, rfl⟩; exact ⟨_, (map_sectionAction g x).symm⟩)

theorem off_second {t} (m : s ∈ Y.all.sec ↑(b - a)) (n : t ∈ Y.all.sec ↑(c - b)) : off Rk (hit M b c t) ≤ off Rk (hit M a b s) + off Rk (hit M a c (t * s)) := by
  rw [show hit M a c (t * s) = hit M b c t ∘ₗ hit M a b s from LinearMap.ext fun x => (sectionAction_sectionAction m n x).symm]
  generalize hit M a b s = f, hit M b c t = g
  refine (add_le_add ((Rk.triangle _ (g.ker ⊓ f.range) _).trans (add_le_add ((Rk.self_inf ..).trans_le ((Rk.mono_left le_top).trans le_add_self)) ?_))
    (Rk.anti_right (LinearMap.range_comp_le_range f g))).trans_eq (add_assoc ..)
  exact le_trans (Rk.mono (by rintro _ ⟨k, x, rfl⟩; exact ⟨x, k, rfl⟩) (Submodule.map_bot f).le) (Rk.map_le f ..)

theorem off_both (f : M.obj a →ₗ[Kᵐᵒᵖ] M.obj b) (g : M.obj b →ₗ[Kᵐᵒᵖ] M.obj c) : off Rk (g ∘ₗ f) ≤ off Rk f + off Rk g :=
  (add_le_add ((Rk.triangle _ f.ker _).trans ((add_comm ..).trans_le (add_le_add le_rfl (Rk.comap_le f g.ker ⊥)))) ((Rk.triangle _ (.map g ⊤) _).trans
    ((add_comm ..).trans_le (add_le_add ((Rk.anti_right (LinearMap.range_comp f g).ge).trans (Rk.map_le g ..)) (Rk.anti_right (Submodule.map_top g).ge))))).trans_eq (add_add_add_comm ..)

theorem gen_tiny (l : 0 ≤ v.1) (eq : a + v = b) (ge : c.1 ≤ k.1)
    (le : k.1 ≤ (c + v).1) : (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 a ≤ ((Products.GradedSubmodules.gen (M := M) (a := k) ⊤).1 b).comap (hit M a b 1) := by
  subst eq
  refine iSup₂_le fun x deg => ?_
  rintro _ ⟨w, -, rfl⟩
  obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of deg
  have i : 1 ∈ Y.all.sec ↑(k - c) := Y.all.one (sub_nonneg.2 ge)
  have j : s ∈ Y.all.sec ↑(a + v - k) := Y.sec_le (fun p => by have := le p; dsimp at this ⊢; linarith) m
  rw [Submodule.mem_comap, sectionAction_sectionAction m (one_mem l rfl), one_mul, ← mul_one s, ← sectionAction_sectionAction i j]
  exact mem_gen (Tests.Filtration.of_mem ..) _

variable (p θ η) in
def Leaks (f : Y.Fn) (U : Submodule Kᵐᵒᵖ (M.obj a)) (V : Submodule Kᵐᵒᵖ (M.obj b)) : Prop := ∃ (e : Deg H) (τ β : _), (Cvx e ∧ Cvx (θ • p - e)) ∧ τ ∈ Y.all.sec e ∧
  β ∈ Y.all.sec ↑(b + e - a) ∧ (1 - θ ≤ ‖Y.fn τ‖ ∧ ‖Y.fn τ * f - Y.fn β‖ ≤ θ) ∧ Rk (U.map (hit M a (b + e) β)) (V.map (hit M b (b + e) τ)) ≤ .ofReal η

def IsSteady (M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (p : Deg H) : Prop := ∀ ⦃a b : Deg H⦄, Cvx (a - p) → Cvx (b - a) → ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ ⦃f δ U V⦄,
  Leaks (M := M) (a := a) (b := b) p δ θ f U V → RespectsRatios p θ (.ofReal δ + .ofReal ε) f U V

theorem Leaks.tiny {a' b' : Deg H} {f U V} (h : Leaks (M := M) (a := a) (b := b) p η θ f U V) (pos : 0 ≤ (a' - a).1) (le : (a' - a).1 ≤ (b' - b).1) :
    Leaks p η θ f (U.map (hit M a a' 1)) (V.map (hit M b b' 1)) := by
  obtain ⟨e, τ, β, narrow, m, n, near, l⟩ := h
  have k : β ∈ Y.all.sec ↑(b' + e - a') := Y.sec_le (fun p => by have := le p; dsimp at this ⊢; linarith) n
  have one : 1 ∈ Y.all.sec ↑(b' + e - (b + e)) := one_mem (pos.trans le) (by abel)
  refine ⟨e, τ, β, narrow, m, k, near, le_of_eq_of_le ?_ ((Rk.map_le (hit M (b + e) (b' + e) 1) ..).trans l)⟩
  simp only [← Submodule.map_comp]
  refine congrArg₂ (fun f g => Rk (.map f U) (.map g V)) (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_) <;> simp only [LinearMap.comp_apply]
  · rw [sectionAction_sectionAction (Y.all.one pos) k, sectionAction_sectionAction n one, mul_one, one_mul]
  rw [sectionAction_sectionAction (Y.all.one (pos.trans le)) (Summit.Model.Over.mem_step m b'), sectionAction_sectionAction (Summit.Model.Over.mem_step m b) one, mul_one, one_mul]

theorem LiesOn.map {α β : Type} [Fintype α] [Fintype β] {S} {U : Submodule Kᵐᵒᵖ (α → K)} {A : Matrix β α K} (h : LiesOn S U) (sub : range TestsBoundedBy.odd ⊆ S)
    (l : ∀ i j, Lies (.range TestsBoundedBy.odd) (A i j)) : LiesOn S (U.map (Mx.lin A)) := by
  classical
  obtain ⟨Q, k, e⟩ := h
  obtain ⟨J, rfl⟩ : ∃ J : Site ↪ Site, Set.range J = S := by
    obtain ⟨f⟩ : Nonempty (Site ≃ S) := Function.Embedding.antisymm (TestsBoundedBy.odd.codRestrict S fun _ => sub ⟨_, rfl⟩) (.subtype _)
    exact ⟨f.toEmbedding.trans (.subtype _), (f.surjective.range_comp _).trans Subtype.range_val⟩
  have pre {x : K} (l : Lies (.range J) x) : ∃ y, move J y = x := by
    obtain ⟨T, sub, count, l⟩ := l.exists_countable
    obtain ⟨g, h⟩ := Site.exists_extend (count.preimage J.injective) J.injective.injOn
    refine ⟨_, (move_eq J ((l.image g⁻¹).mono ?_) h).trans (smul_inv_smul ..)⟩
    rintro _ ⟨_, m, rfl⟩; obtain ⟨s, rfl⟩ := sub m
    rw [← h s m]; simpa
  choose Q' q using fun i j => pre (k i j)
  choose W' w using fun i j => pre ((l i j).mono sub)
  obtain ⟨R, r⟩ := Mx.exists_eq_img (Mx.fg_img (Matrix.of W' * Matrix.of Q' : Matrix β α K))
  refine ⟨R.map (moveHom J), fun _ _ => (QuaternionForms.lies_move J (Nominal.lies _)).mono (Set.image_subset_range ..), ?_⟩
  rw [← Values.grow_img, ← r, Values.grow_img, Matrix.map_mul, show (Matrix.of W').map (moveHom J) = A from Matrix.ext w, show (Matrix.of Q').map (moveHom J) = Q from Matrix.ext q]
  refine le_antisymm ?_ (saturated_iff_fg.2 (Mx.fg_img _) ?_) <;> rw [Mx.img_mul, e]
  exacts [Rk.le_closure_iff.2 (le_zero_iff.1 ((Rk.map_le ..).trans_eq (by simp))), (Rk.closure_left ..).trans (Rk.eq_zero (Submodule.map_mono (Rk.le_closure _)))]

end

variable {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

def Sends (U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) (η : ℝ) (T : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj c)) (o a b : Deg H) (s : X.self.Ring) : Prop :=
  ∃ y : Fin (d + 1) → Subring.center X.self.Ring, Products.Lat.Divides X.self y ↑(b - a) (d • (b - a).1) ∧ ∀ i,
    Rk (T.map (hit M c b (y i * s))) (U b) ≤ .ofReal η ∧ Rk ((U o).map (hit M o b (y i))) (U b) ≤ .ofReal η

structure Stock (O : Order X H) (low : Deg H → Deg H) (k₀ o₀ : Deg H) (g : ∀ j, M ⟶ W j) (U : Deg H → ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) (h : Deg H) (n : ℕ) (C η θ θ₂ : ℝ) : Prop where
  onto (j a : _) : Function.Surjective ((g j).app a).hom
  sides (j : Bool) : ∀ a ∈ O.rows, ∃ x : Fin (d + 1) → Subring.center X.self.Ring, (∀ i, (x i).1 ∈ X.self.all.sec k₀) ∧ ∀ i ≤ n, letI b := low a + i • k₀
    kos Rk (W j) (X.self.all.cen k₀ <| x ·) k₀ b ≤ .ofReal η ∧ dm (socle (W j) b h) ≤ η ∧ 2 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) ≤ 1
  ties : ∀ a ∈ O.rows, IsNearIsoToQuotients ⊤ (U a (low a)) (fun j => ((g j).app _).hom.ker) (.ofReal η) ∧
    letI Z := ((g true).app (low a)).hom.ker ⊓ ((g false).app _).hom.ker
    Rk Z (U a (low a)) ≤ .ofReal η ∧ Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := k₀ + o₀) ⊤).1 (low a) ⊔ Z ⊓ U a (low a)) ≤ .ofReal η
  kills (j : Bool) : ∀ a ∈ O.rows, ∀ z ∈ O.𝒵, (W j).act a (a + z) (X.self.all.of z 1) = 0
  units (j : Bool) {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.units → (a - low a).1 ≤ (b - low b).1 ∧ fixed _ f ∈ X.self.all.sec ↑(low b - low a) ∧
    off Rk (hit (W j) (low a) (low b) (fixed _ f)) ≤ .ofReal η
  letters {f : X.F} : ∀ a ∈ O.rows, ∀ b ∈ O.rows, (b - a, f) ∈ O.letters → ∃ (c σ q : _) (T : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj c)),
    IsSharpRatio O.p θ θ₂ (b - a) (a - c) (ground X.self f) σ q ∧ (Injects M O.p θ (η / 2) c ∧ Cvx (low a - c) ∧ dm (U a (low a)) ≤ dm T + η) ∧
    Sends (U a) η T (low a) a (low a + (d + 1 : ℝ)⁻¹ • h) σ ∧ Sends (U b) η T (low b) b (low b + (d + 1 : ℝ)⁻¹ • h) q
  next : ∀ a ∈ O.rows, IsNearIsoToQuotients ⊤ (U a (low a + (d + 1 : ℝ)⁻¹ • h)) (fun j => ((g j).app _).hom.ker) (.ofReal η) ∧
    (dm (socle (W false) (low a + h) h) ≤ η ∧ 2 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W false).obj (low a + h))) ≤ 1) ∧
    ∃ y : Fin (d + 1) → X.self.Ring, (∀ i, y i ∈ X.self.all.sec h) ∧ Rk (⨅ i, (hit (W false) (low a) (low a + h) (y i)).ker) ⊥ ≤ .ofReal η
  base : (∀ a (x : ℝ), low (a + x • O.Z) = low a + x • O.Z) ∧ ∀ a ∈ O.rows, ∀ x ≥ (0 : ℝ), a + x • O.Z ∈ O.rows → ∀ δ > 0, ∀ θ > 0, ∀ᶠ f in comap (ground X.self) (X.self.nearby ↑(x • O.Z)),
    f ∈ O.base → Lies O.takenᶜ f → Leaks O.p δ θ (ground X.self f) (U a (low a)) (U (a + x • O.Z) (low (a + x • O.Z)))

variable (M) in
structure IsTiny (O : Order X H) (low : Deg H → Deg H) (k₀ h : Deg H) (R L : ℝ) (n : ℕ) (η : ℝ) : Prop where
  pos : 0 ≤ (O.k - k₀).1 ∧ Cvx (O.k - k₀) ∧ Cvx (h - ((d + 1) * L) • (O.k - k₀))
  rows : ∀ a ∈ O.rows, ∃ x ∈ Icc 3 R, low a + x • (O.k - k₀) = a
  onto : ∀ a ∈ O.rows, ∀ o ∈ insert h ((· • k₀) '' Iic n), ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
    letI b := low a + o + x • (O.k - k₀); Rk ⊤ (hit M b (b + y • (O.k - k₀)) 1).range ≤ .ofReal η

set_option maxHeartbeats 2000000 in
variable (d) in
theorem exists_store : ∃ (n : ℕ) (c : ℝ), ∀ η > 0, ∀ R ≥ (0 : ℝ), ∃ L, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {ω : ℝ → ℝ}, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ θ in 𝓝[>] 0,
    ∀ s ≥ (0 : ℝ), ∀ᶠ θ₂ in 𝓝[>] 0,
    ∀ {H} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (_ : IsSlim M)
    {W : Bool → _} {g : ∀ j, M ⟶ W j} {O : Order X H}
    {low : Deg H → Deg H} {k₀ o₀} {U : Deg H → ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)} {h C} {F S o₁ : Deg H} (Γ : Values.Bed H 𝕋) {ι},
    Γ.R.IsRowMatrixModel M ι → (∀ a ∈ O.rows, LiesOn (.range TestsBoundedBy.odd ∪ TestsBoundedBy.even '' O.taken) ((U a (low a)).map (ι _)))
    → (∀ j, ∀ a ∈ O.rows, LiesOn (.range TestsBoundedBy.odd) (((g j).app a).hom.ker.map (ι a))) →
    Stock O low k₀ o₀ g U h n C η θ θ₂ → IsTiny M O low k₀ h R L n η → IsSturdy M O.p F S (ω <| max · θ) → Cvx F → (∀ a ∈ O.rows, Cvx (a - F - (4 : ℝ) • O.p)) → IsSteady M O.p →
    X.IsBig H ∧ Transport.IsAmple (X.self.all.rich H) O.p ∧ Cvx k₀ ∧ Cvx h ∧ 1 ≤ C ∧ 2 * C * (c * η) ≤ 1 → Cvx O.Z → Cvx (s • O.p - S) → o₀ + (2 : ℝ) • (O.k - k₀) = o₁ →
    (∀ a ∈ O.rows, Weak.ample H (low a) ∧ Cvx (a - (4 : ℝ) • O.p) ∧ Cvx (S - a - O.p)) → ∃ E : Store O o₁ 𝕋 W C (c * η) θ₂, E.Γ = Γ ∧ ∀ j a, Function.Surjective ((E.g j).app a).hom := by
  obtain ⟨n, flaws⟩ := exists_kos_tiny (d + 1) d
  obtain ⟨E, large, vast⟩ := exists_ge_ge (2 * n + 4 : ℝ) (2 * ((2 * (d + 1) + 3) * (d + 4) + (d + 1)) + 6)
  refine ⟨n, E * (2 * d + 4), fun η η0 R R0 => ?_⟩
  obtain ⟨N, fine⟩ := exists_nat_one_div_lt η0
  refine ⟨(N + 1) * (R + n + 1), fun {P _ X ω} lim => ((eventually_rights X lim η0).and <| (lim.eventually_le_const η0).and (Ioc_mem_nhdsGT one_pos)).mono 
    fun θ letter _ s0 => (letter.1 _ s0).mono fun θ₂ rights => ?_⟩
  rintro H 𝕋 M fin W g O low k₀ o₀ U h C F S o₁ Γ ι of lies odd stock ⟨⟨v0, cv, small⟩, rows, onto⟩ stout cF floor steady ⟨big, am, ck, ch, C1, light⟩ cZ wide start range
  obtain ⟨v, step⟩ : ∃ v, O.k - k₀ = v := ⟨_, rfl⟩
  obtain ⟨ε, eq⟩ : ∃ ε, (2 * d + 4) * η = ε := ⟨_, rfl⟩
  rw [step] at v0 cv small rows onto; rw [mul_assoc E, eq] at light ⊢
  have less : η ≤ ε := by rw [← eq]; exact le_mul_of_one_le_left η0.le (by norm_cast; omega)
  have ε0 := η0.le.trans less; have nε := mul_nonneg n.cast_nonneg ε0
  have E0 : 0 ≤ E := le_trans (by positivity) large
  replace large := mul_le_mul_of_nonneg_right large ε0; replace vast := mul_le_mul_of_nonneg_right vast ε0
  have pos {x : ℝ} (z : 0 ≤ x) : 0 ≤ (x • v).1 := smul_nonneg z v0
  have sum {x y : ENNReal} {a b c : ℝ} (p : x ≤ .ofReal a) (q : y ≤ .ofReal b) (l : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ c) : x + y ≤ .ofReal c := by grw [p, q, ← ENNReal.ofReal_add l.1 l.2.1, l.2.2]
  have slim j := fin.onto (g j) (stock.onto j)
  have below {a} (m : a ∈ O.rows) : Cvx (low a) := Weak.isConvex_of_ample (range a m).1
  have convex {a} (m : a ∈ O.rows) : Cvx a := (rows a m).elim fun x k => k.2 ▸ (below m).add (cv.smul (zero_le_three.trans k.1.1))
  have close j {a o} (m : a ∈ O.rows) (l : o ∈ insert h ((· • k₀) '' Iic n)) {y} (k : y ∈ Icc 0 (R + n + 1)) {b c} (p : low a + o = b) (q : b + y • v = c)
      (old : dm (socle (W j) (low a + o) h) ≤ η ∧ 2 * C * dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj (low a + o))) ≤ 1) :
      Rk ⊤ (hit M b c 1).range ≤ .ofReal η ∧ off Rk (hit (W j) b c 1) ≤ .ofReal ε := by
    obtain ⟨socle, size⟩ := old
    have cb : Cvx b := p ▸ (below m).add (by obtain rfl | ⟨i, -, rfl⟩ := l; exacts [ch, (ck.smul i.cast_nonneg).congr])
    have := slim j cb
    have all (r : ℕ) (le : r < N + 1) := onto a m o l (r * y) ⟨mul_nonneg r.cast_nonneg k.1, mul_le_mul (mod_cast le.le) k.2 k.1 (by positivity)⟩ y
      ⟨k.1, k.2.trans (le_mul_of_one_le_left (by positivity) (by simp))⟩
    rw [p] at all socle size; subst q
    have first := all 0 N.succ_pos; rw [Nat.cast_zero, zero_mul, zero_smul, add_zero] at first
    refine ⟨first, sum (a := (d + 1) * (η + η) + η) ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal ?_)) ((coker_onto _ (stock.onto j _)).trans first)
      ⟨by positivity, η0.le, by linarith only [eq]⟩⟩
    refine (ker_le_socle (h := h) (ω := η) (slim j) cb 1 (X.self.all.one (pos k.1)) (cv.smul k.1) N.succ_pos
      (small.add ((cv.smul (sub_nonneg.2 k.2)).smul ((d + 1) * (N + 1)).cast_nonneg)).congr fun r le => ?_).trans ?_
    · rw [← Nat.cast_smul_eq_nsmul ℝ r, smul_smul]; exact ENNReal.toReal_le_of_le_ofReal η0.le ((coker_onto _ (stock.onto j _)).trans (all r le))
    grw [socle, show dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b)) ≤ 1 from (le_mul_of_one_le_left (Products.Rough.ex_nonneg ..) (by linarith only [C1])).trans size, Nat.cast_succ, fine]
  have near j {a} (m : a ∈ O.rows) (i) (l : i ≤ n) {y} (k : y ∈ Icc 0 (R + n + 1)) {b c} (p : low a + i • k₀ = b) (q : b + y • v = c) :=
    close j m (.inr ⟨i, l, rfl⟩) k p q ((stock.sides j a m).choose_spec.2 i l).2
  have own j {a} (m : a ∈ O.rows) := (rows a m).elim fun x k => near j m 0 n.zero_le (y := x) (b := low a) ⟨zero_le_three.trans k.1.1, by linarith only [k.1.2, n.cast_nonneg (α := ℝ)]⟩ (by simp) k.2
  have above {a} (m : a ∈ O.rows) : 0 ≤ (a - low a).1 := (rows a m).elim fun x k => eq_sub_of_add_eq' k.2 ▸ pos (zero_le_three.trans k.1.1)
  have fill {a Z} (m : a ∈ O.rows) (l : Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := k₀ + o₀) ⊤).1 (low a) ⊔ Z) ≤ .ofReal η) :
      Rk ⊤ ((Products.GradedSubmodules.gen (M := M) (a := O.k + o₁) ⊤).1 a ⊔ Z.map (hit M _ a 1)) ≤ .ofReal (η + η) := by
    obtain ⟨x, k, e⟩ := rows a m
    refine (Rk.triangle ..).trans (sum (own true m).1 ?_ ⟨η0.le, η0.le, le_rfl⟩)
    rw [← Submodule.map_top, Rk.map_left]
    refine (Rk.anti_right (sup_le ((gen_tiny (k := O.k + o₁) (pos (zero_le_three.trans k.1)) e ?_ ?_).trans (Submodule.comap_mono le_sup_left)) (Submodule.map_le_iff_le_comap.1 le_sup_right))).trans l
    · exact (le_add_of_nonneg_right (pos zero_le_three)).trans_eq (congrArg Subtype.val (show k₀ + o₀ + (3 : ℝ) • v = O.k + o₁ by linear_combination (norm := module) start - (3 : ℝ) • step))
    exact (le_add_of_nonneg_right (pos (sub_nonneg.2 k.1))).trans_eq (congrArg Subtype.val (show O.k + o₁ + (x - 3) • v = k₀ + o₀ + x • v by linear_combination (norm := module) (3 : ℝ) • step - start))
  have dims {j a b} (ca : Cvx a) (cb : Cvx b) {f : (W j).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] (W j).obj b} {x} (z : 0 ≤ x) (l : off Rk f ≤ .ofReal x) :
      ex ⊤ f.range ≤ x ∧ |dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj a)) - dm (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((W j).obj b))| ≤ x := by
    obtain ⟨_, _⟩ := And.intro (slim j ca) (slim j cb)
    have a : dm f.ker ≤ x := ENNReal.toReal_le_of_le_ofReal z (le_self_add.trans l); have b : ex ⊤ f.range ≤ x := ENNReal.toReal_le_of_le_ofReal z (le_add_self.trans l)
    have := Products.Rough.dim_map_eq_sub_dim_inf_ker f ⊤; rw [Submodule.map_top, top_inf_eq] at this
    exact ⟨b, abs_le.2 (by constructor <;> linarith only [a, b, this, Products.Rough.ex_of_le (le_top (a := f.range)), Products.Rough.ex_nonneg f.ker ⊥, Products.Rough.ex_nonneg ⊤ f.range])⟩
  have keeps j {a b s} : ((g j).app a).hom.ker ≤ ((g j).app b).hom.ker.comap (hit M a b s) := fun u (i : _ = _) => (map_sectionAction (g j) u).trans ((congrArg _ i).trans (map_zero _))
  have ker j {a} : ((g true).app a).hom.ker ⊓ ((g false).app a).hom.ker ≤ ((g j).app a).hom.ker := by cases j; exacts [inf_le_right, inf_le_left]
  have back j {a} (m : a ∈ O.rows) : Rk (((g j).app a).hom.ker.comap (hit M (low a) a 1)) ((g j).app _).hom.ker ≤ .ofReal ε :=
    (gauge_le Rk ((g j).app (low a)).hom fun u i => ⟨(map_sectionAction (g j) u).symm.trans i, id⟩ : _ ≤ Rk (hit (W j) (low a) a 1).ker ⊥).trans (le_self_add.trans (own j m).2)
  have pushed {a} (m : a ∈ O.rows) := (stock.ties a m).1.push (δ := .ofReal ε) _ ((own true m).1.trans (ENNReal.ofReal_le_ofReal less)) (keeps ·) (back · m)
  have sends {a c s} {T : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj c)} (m : a ∈ O.rows) (mem : s ∈ X.self.all.sec ↑(a - c)) (k : Sends (U a) η T (low a) a (low a + (d + 1 : ℝ)⁻¹ • h) s) :
      Rk (T.map (hit M c a s)) ((U a (low a)).map (hit M _ a 1)) ≤ .ofReal (((2 * (d + 1) + 3) * (d + 4) + (d + 1)) * ε) := by
    obtain ⟨⟨y, div, k⟩, ⟨next, old, z, deg, few⟩, x, i, e⟩ := And.intro k (And.intro (stock.next a m) (rows a m))
    have onto := (own true m).1
    have up := ENNReal.ofReal_le_ofReal less
    have three : .ofReal ε + (.ofReal ε + .ofReal ε + .ofReal ε) ≤ (d + 4) * ENNReal.ofReal ε := le_add_self.trans_eq (by ring : d * ENNReal.ofReal ε + _ = _)
    have one := up.trans (le_self_add.trans three)
    have := ((pushed m).mono ((add_le_add le_rfl (le_add_left up)).trans three)).closed (next.mono one) (hit M a _ <| y ·) (fun i => ⟨le_trans (by
      rw [← Submodule.map_comp, show hit M a _ (y i) ∘ₗ hit M _ a 1 = hit M (low a) (low a + (d + 1 : ℝ)⁻¹ • h) (y i) from
        LinearMap.ext fun u => (sectionAction_sectionAction (X.self.all.one (above m)) (div.1 i) u).trans (by rw [mul_one])]; exact (k i).2) one, keeps true⟩) ?_ ?_
    · refine (Rk.triangle ..).trans ((add_le_add (rk_iInf (η := .ofReal ε) _ fun i => ?_) this).trans_eq ?_)
      · rw [← Submodule.map_comp, show hit M a _ (y i) ∘ₗ hit M c a s = _ from LinearMap.ext (sectionAction_sectionAction mem (div.1 i))]; exact (k i).1.trans up
      rw [ENNReal.ofReal_mul' ε0]; norm_cast; push_cast; ring
    · have small : Cvx (h - (d + 1) • (low a + (d + 1 : ℝ)⁻¹ • h - a)) := ((cv.smul (zero_le_three.trans i.1)).smul (d + 1).cast_nonneg).congr (by
        rw [eq_sub_of_add_eq' e]; match_scalars <;> field_simp <;> ring)
      refine (gauge_le Rk ((g false).app a).hom fun u k => ⟨le_socle div small (add_sub_cancel ..) ((Submodule.mem_iInf _).2 fun i =>
        (map_sectionAction (g false) u).symm.trans ((Submodule.mem_iInf _).1 k i)), id⟩ : _ ≤ Rk (socle (W false) a h) ⊥).trans ((socle_tiny deg (above m)).trans ?_)
      grw [few, coker_onto _ (stock.onto false _), onto, up, le_self_add.trans (close false m (.inl rfl) (y := x) (c := a + h)
        ⟨zero_le_three.trans i.1, by linarith only [i.2, n.cast_nonneg (α := ℝ)]⟩ rfl (by linear_combination (norm := module) e) old).2]
      exact (le_self_add (b := ENNReal.ofReal ε)).trans_eq (by push_cast; ring)
    refine (Rk.triangle _ ((hit M (low a) a 1).range ⊓ _) _).trans (le_trans (add_le_add ((Rk.inf_self ..).trans_le ((Rk.mono_left le_top).trans (onto.trans up))) ?_) three)
    rw [← Submodule.map_comap_eq]
    exact (Rk.map_le ..).trans ((Rk.triangle ..).trans (add_le_add ((Rk.inf_inf ..).trans (add_le_add (back true m) (back false m))) ((stock.ties a m).2.1.trans up)))
  obtain ⟨w, chart, -⟩ := X.self.all.params O.ample.nef
  refine ⟨⟨Γ, M, ι, of, g, fun a => ⨆ _ : a ∈ O.rows, (U a (low a)).map (hit M _ a 1), w, fun a => ?_, fun j a m => ?_, fun a m => ?_, stock.kills, fun j f a m b l k => ?_, fun {f} a m b l k => ?_,
    fun a m x z l δ δ0 => ?_⟩, rfl, stock.onto⟩
  · by_cases m : a ∈ O.rows; swap
    · rw [iSup_neg m, Submodule.map_bot]; exact ⟨0, fun _ _ => ⟨∅, empty_subset _, countable_empty, fun _ _ => smul_zero _⟩,
        le_antisymm (by rintro _ ⟨_, rfl⟩; simp) ((saturated_bot (by simp)).trans bot_le)⟩
    have one := X.self.all.one (above m); have good := Γ.good (range a m).1
    obtain ⟨x, k, e⟩ := rows a m
    rw [iSup_pos m, ← Submodule.map_comp, show ι a ∘ₗ hit M _ a 1 = Mx.lin (Γ.R.act (low a) a 1) ∘ₗ ι _ from
      LinearMap.ext fun u => (of.comm good (e ▸ Γ.G.add good (cv.smul (zero_le_three.trans k.1))) one u).symm, Submodule.map_comp]
    exact (lies a m).map subset_union_left fun i j =>
      (Weak.lies_of_spare countable_empty fun g _ => congrFun₂ ((Γ.smul g one).symm.trans (congrArg _ (smul_one g))) i j).mono (by simp)
  · obtain ⟨⟨x, k, e⟩, ⟨y, deg, old⟩, -, -, gen⟩ := And.intro (rows a m) (And.intro (stock.sides j a m) (stock.ties a m))
    refine ⟨odd j a m, ?_, ?_, ?_⟩
    · have mem (r : ℕ) (l : r ≤ n + 1) : x + r ∈ Icc 0 (R + n + 1) := ⟨add_nonneg (zero_le_three.trans k.1) r.cast_nonneg, by grw [k.2, l, add_assoc, Nat.cast_succ]⟩
      have := @flaws P 𝕋.base.C _ _ d X X.self H (W j) (low a) a k₀ v y 1 1 w (.ofReal (2 * ε)) deg (X.self.all.one (above m))
      rw [add_eq_of_eq_sub' step.symm] at this
      refine (this (Products.Spans.divides_of_isChart _ chart) (fun i l => ⟨(old i l).1.trans (ENNReal.ofReal_le_ofReal (by linarith only [less, ε0])), fun r le => ?_⟩) (X.self.all.one v0)).trans (by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]; exact ENNReal.ofReal_le_ofReal (by linarith only [ε0, large]))
      have q : low a + i • k₀ + (x + r) • v = a + r • v + i • k₀ := by linear_combination (norm := module) e
      have first := (near j m i l (mem r (by omega)) rfl q).2
      rw [one_pow, one_mul]
      exact ⟨first.trans (ENNReal.ofReal_le_ofReal (by linarith only [ε0])), (off_second (one_mem (pos (mem r (by omega)).1) q) (one_mem v0 rfl)).trans (sum first
        ((one_mul (1 : X.self.Ring)).symm ▸ (near j m i l (mem (r + 1) (by omega)) rfl (by linear_combination (norm := module) e)).2) ⟨ε0, ε0, (two_mul ε).ge⟩)⟩
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [← LinearMap.range_eq_top.2 (stock.onto j a), ← Submodule.map_top, Rk.map_left]
      exact (Rk.anti_right (sup_le (Submodule.le_comap_map ..) (Submodule.map_le_iff_le_comap.2 fun u i => by simp [map_sectionAction, show ((g j).app _).hom u = 0 from ker j i.1]))).trans
        ((fill m gen).trans (ENNReal.ofReal_le_ofReal (by linarith only [less, nε, ε0, large])))
    have := (old 0 n.zero_le).2.2; rw [zero_smul, add_zero] at this
    nlinarith only [this, light, (abs_le.1 (dims (below m) (convex m) ε0 (own j m).2).2).1, C1, nε, ε0, large]
  · obtain ⟨-, -, gen⟩ := stock.ties a m
    have ties := pushed m
    rw [iSup_pos m]
    replace ties := ties.mono (sum (c := E * ε) le_rfl le_rfl ⟨ε0, η0.le, by linarith only [less, nε, ε0, large]⟩)
    exact ⟨ties, fun j => ties.full ((fill m gen).trans (ENNReal.ofReal_le_ofReal (by linarith only [less, nε, ε0, large]))) (Submodule.map_mono inf_le_right) j
      (Submodule.map_le_iff_le_comap.2 ((inf_le_left.trans (ker j)).trans (keeps j)))⟩
  · obtain ⟨le, mem, old⟩ := stock.units j a m b l k
    have sec : fixed _ f ∈ X.self.all.sec ↑(b - a) := X.self.sec_le (fun p => by have := le p; dsimp at this ⊢; linarith only [this]) mem
    have := off_second (M := W j) (X.self.all.one (above m)) sec
    rw [mul_one, ← one_mul (fixed _ f), show hit (W j) (low a) b (1 * fixed _ f) = _ ∘ₗ _ from LinearMap.ext fun u => (sectionAction_sectionAction mem (X.self.all.one (above l)) u).symm, one_mul] at this
    exact (dims (convex m) (convex l) (by positivity) (this.trans (sum (own j m).2 ((off_both ..).trans (sum (c := η + ε) old (own j l).2 ⟨η0.le, ε0, le_rfl⟩))
      ⟨ε0, by positivity, by linarith only [less, nε, ε0, large]⟩))).imp_right fun k => sub_le_iff_le_add'.1 (le_of_abs_le k)
  · rw [iSup_pos m, iSup_pos l]
    obtain ⟨c, σ, q, T, ratio, ⟨clean, -, long⟩, den, num⟩ := stock.letters a m b l k
    have cp : Cvx O.p := am.nef
    replace den := sends m ratio.den den; replace num := sends l (sub_add_sub_cancel b a c ▸ ratio.num) num
    obtain ⟨_, _, _⟩ := And.intro (fin (convex m)) (And.intro (fin (below m)) (@fin c (((range a m).2.1.add (.of ratio.narrow)).add (cp.smul (x := 4 - θ) (by linarith only [letter.2.2.2]))).congr))
    have high {a} (m : a ∈ O.rows) : Cvx (S - a) := ((range a m).2.2.add cp).congr
    replace clean := clean.mono (𝟙 M) (fun _ _ => id) (half_le_self η0.le)
    have inj : dm (T ⊓ (hit M c a σ).ker) ≤ η := ENNReal.toReal_le_of_le_ofReal η0.le <| (Rk.mono_left inf_le_right).trans (clean ratio.convex ratio.narrow ratio.den ratio.rank)
    have swap (A B : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a)) : ex A B = dm A - dm (A ⊓ B) := (congrArg ENNReal.toReal (Rk.self_inf A B)).symm.trans (Products.Rough.ex_of_le inf_le_left)
    have first : ex ((U a (low a)).map (hit M _ a 1)) (T.map (hit M c a σ)) ≤ ((2 * (d + 1) + 3) * (d + 4) + (d + 1)) * ε + 2 * η := by
      have : ex _ _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) den
      rw [swap] at this ⊢; rw [inf_comm]
      linarith only [this, inj, long, Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M c a σ) T, Products.Rough.dim_map_eq_sub_dim_inf_ker (hit M _ a 1) (U a (low a)), Products.Rough.ex_nonneg (U a (low a) ⊓ (hit M _ a 1).ker) ⊥]
    refine fun _ _ _ r => (rights big am stout cF clean ⟨floor a m, high m⟩ (wide.add (high l)).congr ratio ((Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal first)) num r).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul' η0.le]
    exact sum (sum le_rfl le_rfl ⟨by positivity, by positivity, le_rfl⟩) le_rfl ⟨by positivity, by positivity, by linarith only [vast, less]⟩
  filter_upwards [(steady (a := a) (b := a + x • O.Z) ((range a m).2.1.add ((Cvx.of am.nef).smul zero_le_three)).congr (cZ.smul z).congr _ (half_pos δ0)).and (Ioc_mem_nhdsGT one_pos)] with θ k
  filter_upwards [stock.base.2 a m x z l _ (half_pos δ0) θ k.2.1] with f leak i j
  rw [iSup_pos m, iSup_pos l]
  exact fun _ _ _ r => (k.1 ((leak i j).tiny (above m) (by rw [stock.base.1, add_sub_add_right_eq_sub])) r).trans (sum le_rfl le_rfl ⟨(half_pos δ0).le, (half_pos δ0).le, (add_halves δ).le⟩)

end FormsAsCovers.Summit.Robustness.Compare
