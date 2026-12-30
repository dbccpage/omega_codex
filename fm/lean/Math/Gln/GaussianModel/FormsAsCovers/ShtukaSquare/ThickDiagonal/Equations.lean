import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ZeroEstimate.DegreeExchange
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Main
import Gln.GaussianModel.QuaternionForms.ValuedField.Depth.Main
import Gln.GaussianModel.QuaternionForms.Plane.Basic.DirectIntegral

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology 𝔸
open QuaternionForms hiding red ulim
open Grand.Variety (late ev od)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {E : Type} [VField E] {A A' : Set (Label n)} {θ θ' ε ε' r : ℝ} {h : Label n}

theorem rks_tensor_le {a b : E} (h : a ⫫ b) (int : 0 ≤ v a) (θ r : ℝ) : rks r (a * b) ≤ rks θ a * rks r b + (1 - rks θ a) * rks (r - θ) b := by
  obtain ⟨c, s, k⟩ := exists_splits_apart θ h
  have x := QuaternionForms.rks_tensor_le (e := a * c * a) (a := b) (C := 0) (Apart.symm (by apart))
    (le_v_iff_rks.2 fun r l => (s.rks_first r).trans (rks_eq_zero_of_le (r := 0) int (min_lt_of_left_lt l))) r
  have y := QuaternionForms.rks_tensor_le (e := a - a * c * a) (a := b) (C := θ) (Apart.symm (by apart)) (le_v_of_rks (by simp [s.rks_rest])) r
  have := rks_nonneg (r - θ) b
  rw [s.rank_first, sub_zero] at x; grw [s.rank_rest, GaussianFoundations.Laurent.rank_le_one] at y
  grw [← x, ← y, ← rks_add_le, ← add_mul, add_sub_cancel]

namespace Pair
variable {P : Pair L n} {f g : P.R} {a : ℕ → P.F} {z : P.F →ₒ E} {φ : P.F →ₒ P.F}

section
omit [NeZero n]

theorem mem_poly : f ∈ P.poly ↔ ∃ a : ℕ → P.F, (∀ i, a i ∈ Subring.closure (.range P.y ∪ .range P.x)) ∧ UltraPower.mk late a = f := by
  simp [poly, Subring.mem_iInf]

theorem fst_mem (s : P.R₁) : P.fst s ∈ P.poly := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s; exact mem_poly.2 ⟨_, fun i => Subring.subset_closure (.inl ⟨a i, rfl⟩), by simp⟩

theorem snd_mem (s : P.R₁) : P.snd s ∈ P.poly := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late s; exact mem_poly.2 ⟨_, fun i => Subring.subset_closure (.inr ⟨a i, rfl⟩), by simp⟩

theorem closure_le (φ : P.F →+* P.F) (a : ∀ s, φ (P.y s) ∈ Set.range P.y) (b : ∀ s, φ (P.x s) ∈ Set.range P.x) :
    Subring.closure (.range P.y ∪ .range P.x) ≤ (Subring.closure (.range P.y ∪ .range P.x)).comap φ :=
  Subring.closure_le.2 <| by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩); exacts [Subring.subset_closure (.inl (a s)), Subring.subset_closure (.inr (b s))]

theorem copy_poly (γ : 𝔖) (poly : f ∈ P.poly) : γ • f ∈ P.poly := by
  obtain ⟨a, m, rfl⟩ := mem_poly.1 poly
  exact mem_poly.2 ⟨fun i => γ • a i, fun i => closure_le (MulSemiringAction.toRingHom _ _ γ) (fun s => ⟨_, map_smul P.y γ s⟩) (fun s => ⟨_, map_smul P.x γ s⟩) (m i), by simp⟩

theorem Lifts.poly {σ σ'} (l : P.Lifts φ σ σ') (poly : f ∈ P.poly) : UltraPower.map late φ f ∈ P.poly := by
  obtain ⟨a, m, rfl⟩ := mem_poly.1 poly
  obtain ⟨⟨ψ, e, -⟩, ψ', e', -⟩ := l
  exact mem_poly.2 ⟨fun i => φ (a i), fun i => closure_le φ.toRingHom (fun s => ⟨ψ s, congr($e.symm s)⟩) (fun s => ⟨ψ' s, congr($e'.symm s)⟩) (m i), by simp⟩

theorem along_poly {f : ℕ → P.R} (m : ∀ k, f k ∈ P.poly) : ∀ᶠ k in Model.slow, Model.along k f ∈ P.poly := by
  choose a m e using fun k => mem_poly.1 (m k)
  exact (Model.along_mk a).mono fun k h => mem_poly.2 ⟨_, fun i => m (k i) i, by simpa only [e] using h.symm⟩

end

theorem IsContact.integral (c : P.IsContact z h) {a} (m : a ∈ Subring.closure (.range P.y ∪ .range P.x)) : 0 ≤ v (z a) :=
  (Subring.closure_le (t := (integers E).comap z.toRingHom)).2 (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩); exacts [c.left s, c.right s]) m

omit [NeZero n] in
theorem emb_lift {j : P.F₁ →ₒ P.F} {ψ : P.F₁ →ₒ P.F₁} {σ} (e : φ.comp j = j.comp ψ) (k : (linEmb ψ).comp P.emb = P.emb.comp σ) (z : P.F →ₒ E) {ι : Type} [Finite ι]
    (X : (Sht (matrices L) n).Sub ι) : linEmb ((z.comp φ).comp j) (P.emb X) = linEmb (z.comp j) (P.emb (σ X)) := by
  rw [OpHom.comp_assoc, e, ← OpHom.comp_assoc, linEmb_comp (z.comp j)]; exact congrArg (linEmb _ ·) congr($k X)

theorem IsContact.act {g g' : Label n} (c : P.IsContact z h) (l : P.Lifts φ (Sht.act _ g.1) (Sht.act _ g'.1)) : P.IsContact (z.comp φ) (g⁻¹ * h * g') := by
  obtain ⟨⟨ψ, e, k⟩, ψ', e', k'⟩ := l
  refine ⟨fun a => (c.left (ψ a)).trans_eq congr(v (z ($e.symm a))), fun a => (c.right (ψ' a)).trans_eq congr(v (z ($e'.symm a))), ?_⟩
  convert c.near.act g'.2.1 g'.2.2 using 1 <;> refine SitedFieldEmbedding.ext fun _ _ X => ?_
  · refine (emb_lift e k z _).trans (congrArg (fun X => linEmb (z.comp P.y) (P.emb X)) ?_)
    exact (Sht.act_act X g.2.1 (g⁻¹ * h * g').2.1).trans (.trans (by simp [mul_assoc]) (Sht.act_act X h.2.1 g'.2.1).symm)
  · exact emb_lift e' k' z X

theorem IsContact.flow {ξ : ℝ} (c : P.IsContact z h) (l : P.Lifts φ (Sht.flow _ n ξ) (Sht.flow _ n ξ)) : P.IsContact (((Rescale.of ξ.exp⁻¹).comp z).comp φ) h := by
  obtain ⟨⟨ψ, e, k⟩, ψ', e', k'⟩ := l
  have s := Rescale.scales (E := E) (inv_pos.2 ξ.exp_pos)
  have pos {a : E} (p : 0 ≤ v a) : 0 ≤ v (Rescale.of ξ.exp⁻¹ a) := (mul_nonneg (by positivity) p).trans_eq (s.2 a).symm
  refine ⟨fun a => pos ((c.left (ψ a)).trans_eq congr(v (z ($e.symm a)))), fun a => pos ((c.right (ψ' a)).trans_eq congr(v (z ($e'.symm a)))), ?_⟩
  convert c.near.flow ξ s using 1 <;> refine SitedFieldEmbedding.ext fun _ _ X => ?_
  · exact (emb_lift e k _ _).trans (by simp [linEmb_comp, Sht.act_flow])
  · exact (emb_lift e' k' _ _).trans (by simp [linEmb_comp])

theorem Vanishes.mono {a : P.F} (h : P.Vanishes A θ ε a) (p : θ' ≤ θ) (q : ε ≤ ε') : P.Vanishes A θ' ε' a :=
  fun _ _ _ g m c => (rks_mono _ p).trans ((h g m c).trans q)

theorem nearly_mk : P.Nearly A θ ε (.mk late a) ↔ ∀ δ > 0, ∀ᶠ i in late, P.Vanishes A (θ - δ) (ε + δ) (a i) := by
  refine ⟨fun h δ p => h a rfl _ (by linarith) _ (by linarith), fun h b e θ' p ε' q => ?_⟩
  obtain ⟨δ, pos, l⟩ := exists_between (lt_min (sub_pos.2 p) (half_pos (sub_pos.2 q)))
  rw [lt_min_iff] at l
  filter_upwards [h δ pos, ((UltraPower.mk_eq_mk late).1 e).eventually_le_const pos] with i h k E _ z g m c
  grw [← add_sub_cancel (a i) (b i), map_add, rks_add_le, h.mono (θ' := θ') (by linarith) le_rfl g m c, rks_le_rank, z.rank_map]; linarith

namespace Nearly

theorem mono (h : P.Nearly A θ ε f) (p : θ' ≤ θ) (q : ε ≤ ε') : P.Nearly A θ' ε' f := fun a e _ x _ y => h a e _ (x.trans_le p) _ (q.trans_lt y)
theorem subset (h : P.Nearly A θ ε f) (l : A' ⊆ A) : P.Nearly A' θ ε f := fun a e _ x _ y => (h a e _ x _ y).mono fun _ h _ _ _ g m => h g (l m)
theorem empty : P.Nearly ∅ θ ε f := fun _ _ _ _ _ _ => .of_forall fun _ _ _ _ _ => False.elim

theorem union (h : P.Nearly A θ ε f) (k : P.Nearly A' θ ε f) : P.Nearly (A ∪ A') θ ε f := fun a e _ x _ y =>
  ((h a e _ x _ y).and (k a e _ x _ y)).mono fun _ h _ _ _ g m => m.elim (h.1 g) (h.2 g)

theorem of_forall (h : ∀ δ > 0, P.Nearly A (θ - δ) (ε + δ) f) : P.Nearly A θ ε f := fun a e θ' p ε' q => by
  obtain ⟨δ, pos, l⟩ := exists_between (lt_min (sub_pos.2 p) (sub_pos.2 q))
  rw [lt_min_iff] at l
  exact h δ pos a e _ (by linarith) _ (by linarith)

theorem of_norm (h : ‖f‖ ≤ ε) : P.Nearly A θ ε f := fun a e _ _ _ q =>
  ((UltraPower.tendsto_rank late a).eventually_le_const ((e ▸ h).trans_lt q)).mono fun _ l _ _ z _ _ _ => (rks_le_rank ..).trans ((z.rank_map _).trans_le l)

theorem of_poly (poly : f ∈ P.poly) : P.Nearly A 0 0 f := by
  obtain ⟨a, m, rfl⟩ := mem_poly.1 poly
  exact nearly_mk.2 fun δ p => .of_forall fun i _ _ _ _ _ c => (rks_eq_zero_of_le (r := 0) (c.integral (m i)) (by linarith)).trans_le (by linarith)

protected theorem add (h : P.Nearly A θ ε f) (k : P.Nearly A θ ε' g) : P.Nearly A θ (ε + ε') (f + g) := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late f; obtain ⟨b, rfl⟩ := UltraPower.mk_surjective late g
  rw [← map_add, nearly_mk]; intro δ p
  filter_upwards [h a rfl (θ - δ) (by linarith) (ε + δ / 2) (by linarith), k b rfl (θ - δ) (by linarith) (ε' + δ / 2) (by linarith)] with i h k E _ z g m c
  grw [Pi.add_apply, map_add, rks_add_le, h g m c, k g m c]; linarith

protected theorem mul (h : P.Nearly A θ ε f) (k : P.Nearly A θ' ε' g) : P.Nearly A (θ + θ') (ε + ε') (f * g) := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late f; obtain ⟨b, rfl⟩ := UltraPower.mk_surjective late g
  rw [← map_mul, nearly_mk]; intro δ p
  filter_upwards [nearly_mk.1 h _ (half_pos p), nearly_mk.1 k _ (half_pos p)] with i h k E _ z g m c
  grw [Pi.mul_apply, map_mul, show θ + θ' - δ = θ - δ / 2 + (θ' - δ / 2) by ring, rks_mul_le, h g m c, k g m c]; linarith

theorem mul_left (h : P.Nearly A θ ε f) (m : g ∈ P.poly) : P.Nearly A θ ε (g * f) := by simpa using (of_poly m).mul h
theorem mul_right (h : P.Nearly A θ ε f) (m : g ∈ P.poly) : P.Nearly A θ ε (f * g) := by simpa using h.mul (of_poly m)
protected theorem neg (h : P.Nearly A θ ε f) : P.Nearly A θ ε (-f) := by simpa using h.mul_left (neg_mem (one_mem _))
protected theorem sub (h : P.Nearly A θ ε f) (k : P.Nearly A θ ε' g) : P.Nearly A θ (ε + ε') (f - g) := sub_eq_add_neg f g ▸ h.add k.neg

theorem copy (h : P.Nearly A θ ε f) (γ : 𝔖) : P.Nearly A θ ε (γ • f) := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late f
  simpa only [UltraPower.smul_mk, nearly_mk, Vanishes, map_smul, rks_smul] using h

protected theorem move (h : P.Nearly A θ ε f) (J) : P.Nearly A θ ε (move J f) := let ⟨γ, e⟩ := exists_move_eq J f; e ▸ h.copy γ

theorem act {g g' : Label n} (h : P.Nearly A θ ε f) (l : P.Lifts φ (Sht.act _ g.1) (Sht.act _ g'.1)) (sub : ∀ h ∈ A', g⁻¹ * h * g' ∈ A) :
    P.Nearly A' θ ε (UltraPower.map late φ f) := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late f
  rw [UltraPower.map_mk]
  exact nearly_mk.2 fun δ p => (nearly_mk.1 h δ p).mono fun i h _ _ _ _ m c => h _ (sub _ m) (c.act l)

theorem flow {ξ : ℝ} (h : P.Nearly A θ ε f) (l : P.Lifts φ (Sht.flow _ n ξ) (Sht.flow _ n ξ)) : P.Nearly A (ξ.exp * θ) ε (UltraPower.map late φ f) := by
  obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late f
  rw [UltraPower.map_mk]
  refine nearly_mk.2 fun δ p => (h a rfl (ξ.exp⁻¹ * (ξ.exp * θ - δ)) ((inv_mul_lt_iff₀ ξ.exp_pos).2 (by linarith)) (ε + δ) (by linarith)).mono fun i h E _ z _ m c => ?_
  have s := Rescale.scales (E := E) (inv_pos.2 ξ.exp_pos)
  rw [← Valued.Depth.rks_of_le_v (Rescale.of ξ.exp⁻¹) s.1 (fun r a l => by rw [s.2, EReal.coe_mul]; gcongr) _ (z (φ (a i)))]
  exact h (z := ((Rescale.of ξ.exp⁻¹).comp z).comp φ) _ m (c.flow l)

theorem along {f : ℕ → P.R} (h : ∀ δ > 0, ∀ᶠ k in late, P.Nearly A (θ - δ) (ε + δ) (f k)) : ∀ᶠ k in Model.slow, P.Nearly A θ ε (Model.along k f) := by
  obtain ⟨a, rfl⟩ := Model.exists_terms f
  have := Model.eventually_pos (fun δ p => Model.eventually_slow <| (h _ (half_pos p)).mono fun k h => h (a k) rfl (θ - δ) (by linarith) (ε + δ) (by linarith))
    fun _ _ _ l h => h.mono fun _ h => h.mono (by linarith) (by linarith)
  filter_upwards [this, Model.along_mk a] with k h e
  exact e ▸ nearly_mk.2 h

theorem tensor {α β : ℝ} (h : P.Nearly A θ ε f) (poly : f ∈ P.poly) (apart : f ⫫ g) (x : P.Nearly A r α g) (y : P.Nearly A (r - θ) β g) (le : β ≤ α) :
    P.Nearly A r (ε * α + (1 - ε) * β) (f * g) := by
  obtain ⟨⟨a, b⟩, ⟨m, rfl, rfl⟩, k⟩ : ∃ p : (ℕ → P.F) × (ℕ → P.F),
      ((∀ i, p.1 i ∈ Subring.closure (.range P.y ∪ .range P.x)) ∧ UltraPower.mk late p.1 = f ∧ UltraPower.mk late p.2 = g) ∧ p.1 ⫫ p.2 := by
    obtain ⟨b, e, k⟩ := UltraPower.exists_mk_apart late apart.symm
    obtain ⟨a, h, k⟩ := k.symm.exists_fresh (mem_poly.1 poly) fun γ e a h =>
      ⟨fun i => closure_le (MulSemiringAction.toRingHom _ _ γ) (fun s => ⟨_, map_smul P.y γ s⟩) (fun s => ⟨_, map_smul P.x γ s⟩) (h.1 i),
        (UltraPower.smul_mk late γ a).symm.trans (h.2.symm ▸ e)⟩
    exact ⟨(a, b), ⟨h.1, h.2, e⟩, k⟩
  rw [← map_mul, nearly_mk]; intro δ p
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (α - β + 1)
  filter_upwards [h a rfl (θ - δ / 2) (by linarith) (ε + η) (by linarith), x b rfl (r - δ) (by linarith) (α + η) (by linarith),
    y b rfl (r - δ - (θ - δ / 2)) (by linarith) (β + η) (by linarith)] with i h x y E _ z g l c
  have apart : z (a i) ⫫ z (b i) := z.toNHom.apart (z.toNHom.apart ((k.apply i).symm.apply i)).symm
  have one := sub_nonneg.2 (rks_le_one (θ - δ / 2) (z (a i)))
  grw [Pi.mul_apply, map_mul, rks_tensor_le apart (c.integral (m i)) (θ - δ / 2), y g l c]
  nlinarith [h g l c, x g l c, rks_nonneg (θ - δ / 2) (z (a i))]

end Nearly

def _root_.FormsAsCovers.Blur.Diagonal.translate (h : Label n) : Op (Sht (matrices L) n) →+* Op (Sht (matrices L) n) := Op.mapHom (Sht.act (matrices L) h.1).toHom

variable (P) in
def fam : Op (Sht (matrices L) n) →+* P.R₁ := (UltraPower.diag late).toRingHom.comp P.fixed

end Pair
end FormsAsCovers.Blur.Diagonal
