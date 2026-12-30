import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.CountableVariables
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.CoverBases
import Gln.GaussianModel.AllRanks.VarietyProperties.ShtukaCover
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.Fractions

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal
open MulOpposite
variable {K F G E : Type} [OpField K] [OpField F] [OpField G] [Consts K F] [AddCommGroup E] [Module ℚ E]

section
variable [Consts K G] [Consts F G] {G' : Type} [OpField G'] [Consts K G'] [Consts F G'] {x : AddChar E G} {x' : AddChar E G'}
omit [Module ℚ E] in
theorem adjoins_comp {E' : Type} [AddCommGroup E'] (h : Adjoins K F x) {f : E' →+ E} (i : Injective f) : Adjoins K F (x.compAddMonoidHom f) := ⟨h.tower, fun S a y => by
  simpa [image_image, i.extend_apply] using h.free (S.map ⟨f, i⟩) (extend f a 0) y⟩

omit [Module ℚ E] in
theorem Rk_monomials_le (S : Finset E) (a : E → F) : Rk (span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S)) ⊥ ≤ .ofReal (∑ k ∈ S, ‖a k‖) := by
  rw [ENNReal.ofReal_sum_of_nonneg (by simp)]
  refine le_trans (Rk.mono_left (span_le.2 (image_subset_iff.2 fun k m => ?_))) ((Rk.finsetSup_le S _ ⊥).trans (Finset.sum_le_sum fun k _ => Rk_smul_le (a k) (x k) ⊥))
  exact Finset.le_sup (f := fun k => Fᵐᵒᵖ ∙ op (a k) • x k) m (Submodule.mem_span_singleton_self _)

omit [Module ℚ E] in
theorem eq_zero_of_sum (h : Adjoins K F x) {S : Finset E} {a : E → F} (e : ∑ k ∈ S, x k * emb F G (a k) = 0) {k} (m : k ∈ S) : a k = 0 := by
  classical
  have l := h.free S a 0
  simp only [norm_zero, ENNReal.ofReal_zero, mul_zero, add_zero, ideal_zero] at l
  replace l := l.trans <| le_trans (Rk.mono_left (X' := span Fᵐᵒᵖ ((fun k => x k * emb F G (a k)) '' S.erase k)) (span_le.2 (image_subset_iff.2 fun j i => by
    obtain rfl | n := eq_or_ne j k
    · rw [← S.add_sum_erase _ m] at e
      rw [mem_preimage, eq_neg_of_add_eq_zero_left e]; exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k m => subset_span ⟨k, m, rfl⟩)
    · exact subset_span ⟨j, Finset.mem_erase.2 ⟨n, i⟩, rfl⟩))) (Rk_monomials_le (x := x) (S.erase k) a)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), ← S.add_sum_erase _ m] at l
  exact norm_le_zero_iff.1 (by linarith)

theorem norm_sum_le_of_adjoins (h : Adjoins K F x) (h' : Adjoins K F x') (c : ∀ k, IsScalar (x k)) (c' : ∀ k, IsScalar (x' k)) (γ : F →+* F) (T : Finset E) (a : E → F) :
    ‖∑ k ∈ T, x' k * emb F G' (γ (a k))‖ ≤ ‖∑ k ∈ T, x k * emb F G (a k)‖ := by
  have free {G : Type} [OpField G] [Consts K G] [Consts F G] {x : AddChar E G} (h : Adjoins K F x) (S : Finset E) (y : G) : S.card * (1 - ‖y‖) ≤ rk (span Fᵐᵒᵖ (x '' S)) (ideal F y) := by
    have := ENNReal.toReal_le_add (h.free S 1 y) (ne_top (toFinite _) le_rfl) (by finiteness)
    simpa [rk, mul_sub] using this
  let π {G : Type} [OpField G] [Consts F G] (x : AddChar E G) (γ : F →+* F) : (E →₀ F) →+ G := Finsupp.liftAddHom fun k => .mk' (fun a => x k * emb F G (γ a)) (by simp [mul_add])
  have single {G : Type} [OpField G] [Consts F G] (x : AddChar E G) (γ k a) : π x γ (.single k a) = x k * emb F G (γ a) := Finsupp.liftAddHom_apply_single ..
  have semi {G : Type} [OpField G] [Consts F G] (x : AddChar E G) (γ) (b : F) (p) : π x γ (op b • p) = op (γ b) • π x γ p := by
    induction p using Finsupp.induction_linear with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add _ _ i j => simp only [smul_add, map_add, i, j]
    | single k a => rw [Finsupp.smul_single, single, single]; simp [mul_assoc]
  let L : (E →₀ F) →ₗ[Fᵐᵒᵖ] G := ⟨(π x (.id F)).toAddHom, fun b => semi x _ b.unop⟩
  have inj : L.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => Finsupp.ext fun k => by_contra fun n => n (eq_zero_of_sum h (S := p.support) (a := p) e (by simpa using n))
  let V (s : E) : E →₀ F := ∑ k ∈ T, .single (s + k) (a k)
  have val {G : Type} [OpField G] [Consts F G] {x : AddChar E G} (c : ∀ k, IsScalar (x k)) (γ s) : π x γ (V s) = (∑ k ∈ T, x k * emb F G (γ (a k))) * x s := by
    rw [← ((c s).commute _).eq]; simp only [V, map_sum, single, Finset.mul_sum, x.map_add_eq_mul, mul_assoc]
  obtain ⟨r, g, mem⟩ := exists_any_grid T
  obtain ⟨b, mem⟩ := (T.eventually_all.2 fun k m => g.mem (mem k m)).exists
  refine (ge_of_tendsto' ((g.tendsto b 0).mul_const _) fun J => ?_).trans_eq (one_mul _)
  rw [zero_add, div_mul_eq_mul_div, le_div_iff₀' (g.card_pos J)]
  have l := Rk_image_le γ (π x' γ) (semi x' γ) (V '' g.box J) (Y := ⊥) (Y' := ⊥) (by simp)
  obtain ⟨i, ker, n⟩ := Volume.exists_exact (∑ k ∈ T, x' k * emb F G' (γ (a k))) 1
  have low := free h' (g.box J) i
  rw [show 1 - ‖i‖ = ‖∑ k ∈ T, x' k * emb F G' (γ (a k))‖ by simpa using sub_eq_of_eq_add n.symm] at low
  have f : (x '' g.box (b + J)).Finite := toFinite _
  have up : rk (span Fᵐᵒᵖ (x '' g.box (b + J))) ⊥ ≤ (g.box (b + J)).card := ENNReal.toReal_le_of_le_ofReal (by simp) (by simpa using Rk_monomials_le (x := x) (g.box (b + J)) (1 : E → F))
  rw [rk_add f le_rfl (inf_le_left (b := ideal F (∑ k ∈ T, x k * emb F G (a k))))] at up
  have rest := (free h _ (∑ k ∈ T, x k * emb F G (a k))).trans (rk_mono f le_rfl le_rfl (sup_le (inf_le_right (a := span Fᵐᵒᵖ (x '' g.box (b + J)))) bot_le))
  refine low.trans (le_trans (b := rk (span Fᵐᵒᵖ (x '' g.box (b + J)) ⊓ ideal F (∑ k ∈ T, x k * emb F G (a k))) ⊥) (ENNReal.toReal_mono (ne_top f inf_le_left) ?_) (by linarith))
  refine le_trans ?_ (l.trans ?_)
  · refine (Rk.anti_right (Y' := (lmul F _).ker) fun z m => (ker z).2 ⟨one_dvd z, m⟩).trans_eq ?_
    simp only [← Rk.map_bot, Submodule.map_span, image_image, val c', lmul_apply]
  rw [← inj, ← Rk.map_bot]
  refine Rk.mono_left ((Submodule.map_span_le ..).2 (forall_mem_image.2 fun s m => ⟨?_, _, val c (.id F) s⟩))
  simp only [V, map_sum]
  exact sum_mem fun k i => (show L (.single (s + k) (a k)) = op (a k) • x (s + k) from single ..) ▸ (Submodule.smul_mem _ (op (a k)) 
    (subset_span (mem_image_of_mem x (show s + k ∈ g.box (b + J) from add_comm b J ▸ g.add m (mem k i)))))
end

variable (K F) in
structure IsCone [Consts K G] [Consts F G] (x : AddChar E G) : Prop where
  scalar (k : E) : IsScalar (x k)
  adjoins : Adjoins K F x
  lift {G' : Type} [OpField G'] [Consts K G'] [Consts F G'] {x' : AddChar E G'} (γ : F →ₒ F) (γ' : F →+* F) : (∀ a, γ' (γ a) = a) → (∀ k, IsScalar (x' k)) → Adjoins K F x' →
    ∃ φ : G →ₒ G', (∀ a, φ (emb F G a) = emb F G' (γ a)) ∧ ∀ k, φ (x k) = x' k
  ext {G' : Type} [OpField G'] {φ ψ : G →ₒ G'} : (∀ a, φ (emb F G a) = ψ (emb F G a)) → (∀ k, φ (x k) = ψ (x k)) → φ = ψ

theorem IsCone.extend [Consts K G] [Consts F G] {x : AddChar E G} (h : IsCone K F x) (γ : F →ₒ F) (γ' : F →+* F) (f : E →+ E) (inv : ∀ a, γ' (γ a) = a) (inj : Injective f) :
    ∃ φ : G →ₒ G, (∀ a, φ (emb F G a) = emb F G (γ a)) ∧ ∀ k, φ (x k) = x (f k) := h.lift (x' := x.compAddMonoidHom f) γ γ' inv (fun _ => h.scalar _) (adjoins_comp h.adjoins inj)

variable (K F E) in
structure Cone where
  G : Type
  [field : OpField G]
  [consts : Consts K G]
  [consts' : Consts F G]
  [serves : Serves K G]
  x : AddChar E G
  out : IsCone K F x
attribute [instance] Cone.field Cone.consts Cone.consts' Cone.serves

variable (K F E) in
theorem nonempty_cone [Countable E] [Serves K F] [Algebra ℚ F] : Nonempty (Cone K F E) := by
  obtain ⟨G, _, _, _, z, _, tower, fixed, free⟩ := exists_many_variables K F E
  obtain ⟨L, _, j, const, sub, top⟩ := ConstSubfield.exists_generated (emb F G) (s := range z) (forall_mem_range.2 fun k g => ⟨1, by simp [fixed]⟩)
  obtain ⟨ι, hι⟩ := exists_lift j (emb F G) fun a => image_subset_range _ _ (const.ge ⟨a, rfl⟩)
  choose y hy using range_subset_iff.1 sub
  obtain ⟨x, hx⟩ : ∃ x : AddChar E L, ∀ k, j (x k) = z k := ⟨⟨y, j.injective (by simp [hy]), fun _ _ => j.injective (by simp [hy, z.map_add_eq_mul])⟩, hy⟩
  let _ : Consts F L := ⟨ι⟩
  let _ : Consts K L := ⟨ι.comp (emb K F)⟩
  have hk (a) : j (emb K L a) = emb K G a := (hι _).trans (tower a)
  have : Serves K L := ⟨fun g T s c f => (Serves.out (K := K) g T (j <| s ·) c f).imp fun θ h => ⟨h.1, h.2.1, fun n => j.injective (by simpa [hk] using h.2.2 n)⟩⟩
  have scalar (k) : IsScalar (x k) := ⟨x.val_isUnit k, fun g => j.injective (by simp [hx, fixed])⟩
  have adj : Adjoins K F x := ⟨fun _ => rfl, fun S a y => (free S a (j y)).trans <| add_le_add (by
    simpa [image_image, hx, show ∀ a, j (emb F L a) = _ from hι] using Rk_image_le (.id F) (j : L →+ G) (fun a s => (map_mul j ..).trans (congrArg _ (hι a)))
      ((fun k => x k * emb F L (a k)) '' S) (Y := ideal F y) (Y' := ideal F (j y)) fun _ => map_dvd j) (by simp)⟩
  have all : ∀ c ∈ consts L, ∃ a, ι a = c := fun c m => (const.le ⟨c, m, rfl⟩).imp fun a e => j.injective ((hι a).trans e)
  have gen : j ⁻¹' range z ⊆ range x := fun _ h => h.imp fun k e => j.injective ((hx k).trans e)
  refine ⟨L, x, scalar, adj, fun {G' _ _ _ x'} γ γ' inv scalar' adj' => ?_, fun a b => ConstSubfield.hom_ext top (fun c m => let ⟨_, e⟩ := all c m; e ▸ a _) fun c m => let ⟨_, e⟩ := gen m; e ▸ b _⟩
  let _ : NRing (L × G') := SubAux.pairs
  let π : (E →₀ F) →+ L × G' := Finsupp.liftAddHom fun k => .mk' (fun a => (x k * ι a, x' k * emb F G' (γ a))) (by simp [mul_add])
  have single (k a) : π (.single k a) = (x k * ι a, x' k * emb F G' (γ a)) := Finsupp.liftAddHom_apply_single ..
  have ind (φ : L × G' →+ L × G') (h : ∀ k a, φ (π (.single k a)) ∈ π.range) : ∀ s ∈ π.range, φ s ∈ π.range := forall_mem_range.2 fun p =>
    Finsupp.induction_linear p (by simp only [map_zero, zero_mem]) (fun _ _ a b => by simpa only [map_add] using add_mem a b) h
  let R : NSubring (L × G') := { π.range with
    one_mem' := ⟨.single 0 1, by rw [single]; simp⟩
    mul_mem' := fun {s t} m n => ind (.mulRight t) (fun k a => ind (.mulLeft _) (fun l b => ⟨.single (k + l) (a * b), by
      simp only [single, AddMonoidHom.coe_mulLeft, Prod.mk_mul_mk, map_mul, AddChar.map_add_eq_mul, ((scalar _).commute (ι _)).mul_mul_mul_comm,
        ((scalar' _).commute (emb F G' _)).mul_mul_mul_comm]⟩) t n) s m
    smul_mem' := fun g s => ind (DistribSMul.toAddMonoidHom _ g) (fun k a => ⟨.single k (g • a), by simp only [single]; simp [(scalar _).fixed, (scalar' _).fixed]⟩) s }
  have mem (k a) : (x k * ι a, x' k * emb F G' (γ a)) ∈ R := ⟨_, single k a⟩
  obtain ⟨φ, e⟩ := ConstSubfield.exists_extend (R := R) (x := ⟨(RingHom.fst L G').comp R.toSubring.subtype, fun _ _ => rfl⟩)
    (fun c m => let ⟨a, e⟩ := all c m; ⟨⟨_, mem 0 a⟩, show x 0 * ι a = c by simpa⟩)
    (top_unique (top.ge.trans (ConstSubfield.adjoin_mono (gen.trans (range_subset_iff.2 fun k => ⟨⟨_, mem k 1⟩, show x k * ι 1 = _ by simp⟩)))))
    ⟨(RingHom.snd L G').comp R.toSubring.subtype, fun _ _ => rfl⟩ <| by
      rintro ⟨_, p, rfl⟩
      change ‖(∑ k ∈ p.support, (x k * ι (p k), x' k * emb F G' (γ (p k)))).2‖ = ‖(∑ k ∈ p.support, (x k * ι (p k), x' k * emb F G' (γ (p k)))).1‖
      rw [Prod.fst_sum, Prod.snd_sum]
      have := norm_sum_le_of_adjoins adj' adj scalar' scalar γ' p.support (γ <| p ·)
      simp only [inv] at this
      exact (norm_sum_le_of_adjoins adj adj' scalar scalar' γ.toRingHom p.support p).antisymm this
  replace e (k a) : φ (x k * ι a) = x' k * emb F G' (γ a) := e ⟨_, mem k a⟩
  exact ⟨φ, fun a => show φ (ι a) = _ by simpa using e 0 a, fun k => by simpa using e k 1⟩

end FormsAsCovers.Blur.True
