import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.ErrorPropagation
import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.StableLine
import Gln.GaussianModel.SteinbergRankThree.Separation.Rigidity.ProjectiveGeometry

namespace SteinbergRankThree.Separation
open Filter Topology Matrix Submodule
open scoped MatrixGroups
universe u

namespace Rigid
variable {ι P : Type*} [MulAction (ι → SL(3, ℝ)) P] {R : P → P → Prop} {σ : Equiv.Perm P} {O V : Set (ι → SL(3, ℝ))} {i : ι} {δ K : ℝ}

def ball (K : ℝ) : Set (ι → SL(3, ℝ)) := {g | ∀ i, Bounded K (g i)}

theorem isCompact_ball : IsCompact (ball (ι := ι) K) := isCompact_pi_infinite fun _ => isCompact_bounded K

theorem one_mem_ball (k : 1 ≤ K) : 1 ∈ ball (ι := ι) K := fun _ => Bounded.mono (fun _ => by simp) k

theorem single_mem_ball [DecidableEq ι] (i : ι) {a} (h : Bounded K a) (k : 1 ≤ K) : Pi.mulSingle i a ∈ ball K :=
  (Function.forall_update_iff _ fun _ => Bounded K).2 ⟨h, fun j _ => one_mem_ball k j⟩

def Step (σ τ : P → P) (c : ι → SL(3, ℝ)) : Prop := τ = id ∧ c ∈ ball 11 ∨ τ = σ ∧ c = 1

def Carried (R : P → P → Prop) (σ : P → P) (V : Set (ι → SL(3, ℝ))) (i : ι) (F : P → P → Vec → Vec) : Prop :=
  ∀ ⦃x y τ c e⦄, R x y → Step σ τ c → e ∈ V → R (c • τ x) (e • c • τ y) → ∀ v, ∀ w ∈ ℝ ∙ F x y v,
    (e * c) i • w ∈ ℝ ∙ F (c • τ x) (e • c • τ y) (c i • v)

theorem exists_carried (N : IsNear R σ O (ball 33) V) (cl : Closes O (ball 33) V) (one : 1 ∈ V) (p : 0 < δ) (d : δ ≤ 1)
    (hV : ∀ e ∈ V, Close (δ / 32) (e i • ·)) : ∃ F : P → P → Vec → Vec, (∀ x y, Close δ (F x y)) ∧ Carried R σ V i F := by
  classical
  choose! l a pinch using @exists_pinch
  let A (v : Vec) : ι → SL(3, ℝ) := Pi.mulSingle i (@a v)
  have mem {v} (n : v ≠ 0) : A v ∈ ball 33 := single_mem_ball i ((pinch n).bounded.mono (by norm_num)) (by simp)
  have ex (x y : P) (v : Vec) : ∃ v', ‖v' - v‖ ≤ δ * ‖v‖ ∧
      (R x y → v ≠ 0 → ∃ f, Ray R V (A v) x y f ∧ ∀ w, Tendsto (f · i • w) atTop (𝓝 0) ↔ w ∈ ℝ ∙ v') := by
    by_cases h : R x y ∧ v ≠ 0
    · obtain ⟨f, r⟩ := exists_ray N (mem h.2) h.1
      refine ((pinch h.2).stable p d (f := (f · i)) (by simp [r.zero]) fun n => ?_).imp fun _ k => ⟨k.1, fun _ _ => ⟨f, r, k.2⟩⟩
      obtain ⟨e, he, k⟩ := r.succ n
      exact ⟨e i, hV e he, by simp [k, A]⟩
    · exact ⟨v, by simp [p], by tauto⟩
  choose F close hF using ex
  refine ⟨F, close, fun x y τ c e h s he h' v w hw => ?_⟩
  by_cases n : v = 0
  · have : F x y v = 0 := by simpa [n] using close x y v
    simp [show w = 0 by simpa [this] using hw]
  have n' := (smul_ne_zero_iff_ne (c i)).2 n
  obtain ⟨f, r, t⟩ := hF _ _ _ h n
  obtain ⟨f', r', t'⟩ := hF _ _ _ h' n'
  have hc : c ∈ ball 11 := s.elim (·.2) (·.2 ▸ one_mem_ball (by simp))
  have b (k : ℕ) : A (c i • v) ^ k * c * (A v ^ k)⁻¹ ∈ ball 33 := fun j => by
    by_cases z : j = i
    · simpa [A, z] using ((pinch n).parallel (pinch n') (hc i) (by simp) k).mono (L := 33) (by norm_num)
    · simpa [A, z] using (hc j).mono (L := 33) (by norm_num)
  have L := ladder N cl one (mem n') he b (fun k => by
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl⟩ := s
    · exact ⟨fun _ _ => rfl, fun h => N.step h _ (b k)⟩
    · exact ⟨N.comm, fun h => by simpa using N.next h⟩) r r'
  refine (t' _).1 (squeeze_zero_norm (fun k => ?_) (by simpa using ((((t w).2 hw).norm.const_mul 33).const_mul (1 + δ / 32)).const_mul (1 + δ / 32)))
  obtain ⟨g, hg, q, hq, z⟩ := L k
  grw [← b k i _, ← (hV q hq).le, ← (hV g hg).le]
  simp only [← mul_smul, ← mul_assoc]
  exact congr(‖$z i • w‖).le

theorem Carried.planar {F : P → P → Vec → Vec} (hF : Carried R σ V i F) (N : IsNear R σ O (ball 33) V) (close : ∀ x y, Close (1 / 100) (F x y))
    (hV : ∀ e ∈ V, Close (1 / 100) (e i • ·)) {x y} (h : R x y) : Planar (F x y) := fun v₀ v₁ v₂ z => by
  classical
  obtain ⟨l, n, hl⟩ := exists_mulVec_eq_zero_iff.2 ((triple_product_eq_det ..).symm.trans z)
  obtain ⟨b, hb, half⟩ := exists_halving n
  let B : ι → SL(3, ℝ) := Pi.mulSingle i b
  obtain ⟨f, r⟩ := exists_ray (a := B) N (single_mem_ball i (hb.mono (by norm_num)) (by simp)) h
  have T {v} (z : v ⬝ᵥ l = 0) : Tendsto (f · i • F x y v) atTop (𝓝 0) := by
    have stay (n : ℕ) : ∃ w, l ⬝ᵥ w = 0 ∧ f n i • F x y v ∈ ℝ ∙ F (B ^ n • x) (f n • y) w := by
      induction n with
      | zero => exact ⟨v, by rwa [dotProduct_comm], by simp [r.zero]⟩
      | succ n ih =>
        obtain ⟨w, z, k⟩ := ih
        obtain ⟨e, he, s⟩ := r.succ n
        have := hF (c := B) (r.near n) (.inl ⟨rfl, single_mem_ball i hb (by simp)⟩) he (by simpa [s, pow_succ', mul_smul] using r.near (n + 1)) _ _ k
        exact ⟨B i • w, by simp [B, half w z, z], by simpa [s, pow_succ', mul_smul] using this⟩
    refine squeeze_zero_norm (fun n => le_geom (u := fun n => ‖f n i • F x y v‖) (c := 3 / 4) (by norm_num) n fun n _ => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_const _)
    obtain ⟨w, z, k⟩ := stay n
    obtain ⟨t, k⟩ := mem_span_singleton.1 k
    obtain ⟨e, he, s⟩ := r.succ n
    have c := close (B ^ n • x) (f n • y)
    generalize F (B ^ n • x) (f n • y) = G at c k
    simp only [s, Pi.mul_apply, mul_smul, ← k, smul_comm (_ : SL(3, ℝ)) t, norm_smul t, mul_left_comm _ ‖t‖, B, Pi.mulSingle_eq_same]
    gcongr
    have : ‖b • w‖ = 2⁻¹ * ‖w‖ := by simp [half w z, norm_smul]
    linarith [(hV e he).le (b • G w), c w, c.ge w, smul_sub b (G w) w ▸ hb (G w - w), norm_sub_norm_le (b • G w) (b • w), norm_nonneg w]
  have c : Continuous fun q : Vec × Vec × Vec => vol q.1 q.2.1 q.2.2 := by simp only [vol_eq]; fun_prop
  have := (c.tendsto' (0, 0, 0) 0 (by simp [vol])).comp
    ((T (v := v₀) (congrFun hl 0)).prodMk_nhds ((T (v := v₁) (congrFun hl 1)).prodMk_nhds (T (v := v₂) (congrFun hl 2))))
  simpa [Function.comp_def, vol_smul] using this

theorem eventually_correction (hO : O ∈ 𝓝 1) (i : ι) {U : Set SL(3, ℝ)} (hU : U ∈ 𝓝 1) : ∀ᶠ V in (𝓝 1).smallSets,
    ∀ (P : Type u) [MulAction (ι → SL(3, ℝ)) P] (R : P → P → Prop) (σ), IsNear R σ O (ball 33) V → 1 ∈ V →
      ∃ m : P → P → SL(3, ℝ), ∀ x y, R x y → m x y ∈ U ∧
        ∀ τ c, Step σ τ c → ∀ e ∈ V, R (c • τ x) (e • c • τ y) → (e * c) i * m x y = m (c • τ x) (e • c • τ y) * c i := by
  obtain ⟨δ, p, d, H⟩ := exists_matrix hU
  filter_upwards [eventually_closes hO (isCompact_ball (K := 33)), eventually_smallSets_forall.2
    (((continuous_apply i).tendsto (1 : ι → SL(3, ℝ))).eventually (eventually_close (δ := δ / 32) (by positivity)))] with V cl hV P _ R σ N one
  obtain ⟨F, close, hF⟩ := exists_carried N cl one p (by linarith) hV
  choose! m small line using fun x y (h : R x y) =>
    H _ (close x y) (hF.planar N (fun x y => (close x y).mono d) (fun e he => (hV e he).mono (by linarith)) h)
  refine ⟨m, fun x y h => ⟨small x y h, fun τ c s e he h' => (inv_mul_eq_one.1 (eq_one_of_lines fun v => ?_)).symm⟩⟩
  by_cases n : v = 0
  · simp [n]
  obtain ⟨a, ha⟩ := mem_span_singleton.1 (hF h s he h' v _ (line x y h v))
  obtain ⟨b, hb⟩ := mem_span_singleton.1 (line _ _ h' (c i • v))
  have : b ≠ 0 := left_ne_zero_of_smul (hb ▸ (smul_ne_zero_iff_ne _).2 ((smul_ne_zero_iff_ne _).2 n))
  refine mem_span_singleton.2 ⟨a / b, ?_⟩
  rw [mul_smul, eq_inv_smul_iff, smul_comm, mul_smul, mul_smul, ← ha, ← hb, smul_smul, div_mul_cancel₀ _ this]

end Rigid

open Rigid in
theorem rigid (ι : Type*) [Finite ι] : ∃ C : Set (ι → SL(3, ℝ)), IsCompact C ∧ ∀ O ∈ 𝓝 (1 : ι → SL(3, ℝ)), ∀ O' ∈ 𝓝 (1 : ι → SL(3, ℝ)), ∃ V ∈ 𝓝 1,
    ∀ (P : Type u) [MulAction (ι → SL(3, ℝ)) P] (R : P → P → Prop) (σ), IsNear R σ O C V → ∀ x y, R x y →
      ∃ u ∈ O', ∀ (g : ι → SL(3, ℝ)) (n : ℕ), ∃ e ∈ O', R (g • (σ ^ n) x) (e • g • u • (σ ^ n) y) := by
  classical
  refine ⟨ball 33, isCompact_ball, fun O hO O' hO' => ?_⟩
  have := inter_mem hO' (inv_mem_nhds_one _ hO')
  rw [nhds_pi] at this
  obtain ⟨I, -, U, hU, sub⟩ := Filter.mem_pi.1 this
  obtain ⟨V, hV, H⟩ := (eventually_all.2 fun i => eventually_correction.{u} hO i (hU i)).exists_mem_of_smallSets
  refine ⟨V, hV, fun P _ R σ N x y h => ?_⟩
  choose m hm using fun i => H i P R σ N (mem_of_mem_nhds hV)
  let M (x y : P) : ι → SL(3, ℝ) := (m · x y)
  have small {x y} (h : R x y) : M x y ∈ O' ∩ O'⁻¹ := sub fun i _ => (hm i x y h).1
  let Good (x z : P) := ∃ y, R x y ∧ y = M x y • z
  have move {x z τ} {c : ι → SL(3, ℝ)} (s : Step σ τ c) (k : Move R V τ c) : Good x z → Good (c • τ x) (c • τ z) := fun ⟨y, h, q⟩ => by
    obtain ⟨e, he, h'⟩ := k.step h
    have : e * c * M x y = M (c • τ x) (e • c • τ y) * c := funext fun i => (hm i x y h).2 τ c s e he h'
    exact ⟨_, h', by rw [smul_smul (M _ _), ← this, mul_smul, mul_smul, ← k.comm (M x y), ← q]⟩
  let S : Submonoid (ι → SL(3, ℝ)) := ⟨⟨{g | ∀ x z, Good x z → Good (g • x) (g • z)},
    fun a b x z k => by simpa only [mul_smul] using a _ _ (b x z k)⟩, fun x z k => by rwa [one_smul, one_smul]⟩
  have all (g : ι → SL(3, ℝ)) : g ∈ S := Submonoid.pi_mem_of_mulSingle_mem g fun i =>
    mem_of_bounded (S.comap (MonoidHom.mulSingle (fun _ => SL(3, ℝ)) i)) (fun a b x z =>
      move (τ := id) (.inl ⟨rfl, single_mem_ball i (b.mono (by norm_num)) (by simp)⟩)
        ⟨fun _ _ => rfl, fun h => N.step h _ (single_mem_ball i (b.mono (by norm_num)) (by simp))⟩) (g i)
  have pow (n : ℕ) : Good ((σ ^ n) x) ((M x y)⁻¹ • (σ ^ n) y) := by
    induction n with
    | zero => exact ⟨y, h, by simp⟩
    | succ n ih => simpa [pow_succ', N.comm] using move (.inr ⟨rfl, rfl⟩) ⟨N.comm, fun h => by simpa using N.next h⟩ ih
  refine ⟨_, (small h).2, fun g n => ?_⟩
  obtain ⟨z, k, q⟩ := all g _ _ (pow n)
  exact ⟨_, (small k).1, by rwa [← q]⟩

theorem Rigid.holds : Rigid := fun ι _ => rigid ι

end SteinbergRankThree.Separation
