import Gln.GaussianModel.SteinbergForms.Descent.Angles.PencilInterlacing

noncomputable section

namespace SteinbergForms.Descent.Angle
open SteinbergRankThree.Picard.Slices Angles Filter Topology Real Finset Form

variable {I : Type} [DecidableEq I] {C : Type*} [Triangles C] {F G : Form I} {f g : ℝ → Form I} {J : Finset I} {τ : I → ℂ} {a : I → ℝ} {κ : ℂ} {k : I} {γ : ℝ}

structure Tends (f : ℝ → Form I) (F : Form I) : Prop where
  heavy {t : ℝ} : 0 < t → (f t).IsBlockProduct
  coins (t) : (f t).coins = F.coins
  log (S) : Tendsto (fun t => (f t).log S) (𝓝[>] 0) (𝓝 (F.log S))

def Weak (F : Form I) : Prop := ∃ f, Tends f F

theorem tendsto_of_eq {α : Type*} [TopologicalSpace α] {f : ℝ → α} {x : α} (g : ℝ → α) (c : ContinuousAt g 0) (z : g 0 = x) (e : ∀ t > 0, g t = f t) :
    Tendsto f (𝓝[>] 0) (𝓝 x) := z ▸ tendsto_nhdsWithin_congr e c.continuousWithinAt

theorem Form.IsBlockProduct.tends (H : F.IsBlockProduct) : Tends (fun _ => F) F := ⟨fun _ => H, fun _ => rfl, fun _ => tendsto_const_nhds⟩

theorem Form.IsBlockProduct.weak (H : F.IsBlockProduct) : Weak F := ⟨_, H.tends⟩

theorem Tends.add (H : Tends f F) (K : Tends g G) (d : Disjoint F.coins G.coins) : Tends (fun t => f t + g t) (F + G) :=
  ⟨fun p => (H.heavy p).add (K.heavy p) (by rwa [H.coins, K.coins]), by simp [H.coins, K.coins], fun S => (H.log S).add (K.log S)⟩

theorem Weak.add : Weak F → Weak G → Disjoint F.coins G.coins → Weak (F + G) := fun ⟨_, H⟩ ⟨_, K⟩ d => ⟨_, H.add K d⟩

theorem sum_of_add {P : Form I → Prop} (z : P 0) (add : ∀ {F G}, P F → P G → Disjoint F.coins G.coins → P (F + G)) {β : Type*} {t : Finset β}
    {f : β → Form I} (H : ∀ b, P (f b)) (d : Pairwise fun a b => Disjoint (f a).coins (f b).coins) : P (∑ b ∈ t, f b) := by
  induction t using cons_induction with
  | empty => exact z
  | cons b t n ih => rw [sum_cons]; exact add (H b) ih (by simpa [disjoint_biUnion_right] using fun _ m => d (ne_of_mem_of_not_mem m n).symm)

theorem Form.IsBlockProduct.sum {β : Type*} {t : Finset β} {f : β → Form I} (H : ∀ b, (f b).IsBlockProduct) (d : Pairwise fun a b => Disjoint (f a).coins (f b).coins) :
    (∑ b ∈ t, f b).IsBlockProduct := sum_of_add (.const 0) .add H d

theorem Weak.sum {β : Type*} {t : Finset β} {f : β → Form I} (H : ∀ b, Weak (f b)) (d : Pairwise fun a b => Disjoint (f a).coins (f b).coins) :
    Weak (∑ b ∈ t, f b) := sum_of_add (IsBlockProduct.const 0).weak .add H d

theorem Tends.stable (H : Tends f F) (S) : ∀ᶠ t in 𝓝[>] 0, ((f t).on S).IsStable := eventually_nhdsWithin_of_forall fun _ p => stable_on (H.heavy p).stable S

theorem tendsto_on (e : ∀ t, (f t).coins = F.coins) (l : ∀ S, Tendsto (fun t => (f t).log S) (𝓝[>] 0) (𝓝 (F.log S))) (S) :
    Tendsto (fun t => (f t).on S) (𝓝[>] 0) (𝓝 (F.on S)) := tendsto_pi_nhds.2 fun T => by
  simp only [Form.on, e]
  exact (Continuous.tendsto (f := fun z : ℂ => (if T \ F.coins = S \ F.coins then exp z.re else 0, z.im)) (by split <;> fun_prop) _).comp (l T)

theorem Tends.on (H : Tends f F) (S) : Tendsto (fun t => (f t).on S) (𝓝[>] 0) (𝓝 (F.on S)) := tendsto_on H.coins H.log S

theorem Weak.stable : Weak F → F.weight.IsStable := fun ⟨_, H⟩ => by simpa using stable_limit (H.stable ∅) (H.on ∅)

theorem plain_eq_heavy_zero_I : plain J τ = heavy J τ 0 Complex.I := by ext <;> simp

theorem Form.IsBlockProduct.plain (J : Finset I) {τ : ℂ} (p : 0 < τ.im) : (plain J fun _ => τ).IsBlockProduct := by
  rw [plain_eq_heavy_zero_I]; exact .heavy (by simp [p]) (by simp)

theorem isHeavy_plain_const (J : Finset I) (p : 0 < γ) : (plain J fun _ => bias γ).IsBlockProduct := .plain J p

theorem tends_delta (k : I) (p : 0 < γ) :
    Tends (fun t => plain {k} (fun _ => 1 / 2 + γ * ((t⁻¹ : ℝ) * Complex.I)) + const (Real.log (t / γ) - π / 2 * Complex.I)) (delta {k}) := by
  refine ⟨fun _ => .add (.plain _ (by simp [-Complex.ofReal_inv]; positivity)) (.const _) (by simp), by simp, fun S => ?_⟩
  refine tendsto_of_eq (fun t => Complex.log (t / γ / 2 + if k ∈ S then Complex.I else -Complex.I) - π / 2 * Complex.I)
    (.sub (.clog (by fun_prop) (.inr (by split <;> simp))) continuousAt_const) ?_ fun t q => ?_
  · by_cases m : k ∈ S <;> simp [m, Complex.log_I, Complex.log_neg_I]; ring
  have := Complex.ofReal_ne_zero.2 p.ne'
  have := Complex.ofReal_ne_zero.2 q.ne'
  rw [add_comm (plain ..), add_log, const_log, plain_log, sum_singleton, sub_add_eq_add_sub, ← Complex.log_ofReal_mul (by positivity)]
  · congr 2; push_cast; split <;> field
  · split <;> simp [Complex.ext_iff, p.ne', q.ne']

theorem delta_insert (n : k ∉ J) : delta (insert k J) = delta {k} + delta J := by ext <;> simp [n]

theorem weak_delta (R : Finset I) : Weak (delta R) := by
  induction R using Finset.induction with
  | empty => exact (IsBlockProduct.const 0).weak
  | insert k R n ih => exact delta_insert n ▸ .add ⟨_, tends_delta k one_pos⟩ ih (by simpa)

theorem stable_delta (R : Finset I) : (delta R).weight.IsStable := (weak_delta R).stable

@[simps] def extra (J : Finset I) (τ : I → ℂ) (a : I → ℝ) (k : I) (γ : ℝ) : Form I where
  coins := insert k J
  log S := (heavy J τ a (if k ∈ S then Complex.I else Complex.I - γ)).log S + if k ∈ S then 0 else -(π * Complex.I)
  congr h := by simp only [h k (by simp)]; rw [(heavy ..).congr fun j m => h j (mem_insert_of_mem m)]

theorem heavy_update_of_notMem (n : k ∉ J) (x y) : heavy J (Function.update τ k x) (Function.update a k y) κ = heavy J τ a κ := by
  ext; rfl; simp +contextual [Function.update_of_ne (ne_of_mem_of_not_mem _ n)]

theorem continuousAt_log_heavy (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (q : 0 < κ.im) (S) : ContinuousAt (fun κ => (heavy J τ a κ).log S) κ :=
  continuousAt_const.add (.clog (by fun_prop) (.inl (re_neg_I_mul_sub_sum_pos p q S)))

theorem tends_plain (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) {x y : ℂ} (q : ∀ t > (0 : ℝ), 0 < (x + y / t).im) (s : -Complex.I * y ∈ Complex.slitPlane) :
    Tends (fun t => heavy J τ a (x + y / t) + const (Real.log t)) (plain J τ + const (-Complex.I * y).log) := by
  refine ⟨fun t => .add (.heavy p (q _ t)) (.const _) (by simp), fun _ => rfl, fun S => ?_⟩
  simp only [add_log, heavy_log, const_log, add_assoc]
  refine tendsto_const_nhds.add (tendsto_of_eq (fun t => Complex.log (-Complex.I * (y + t * (x - ∑ k ∈ J, a k / if k ∈ S then τ k else τ k - 1))))
    (.clog (by fun_prop) (by simpa using s)) (by simp) fun t r => ?_)
  have := Complex.ofReal_ne_zero.2 r.ne'
  rw [add_comm (Complex.log _), ← Complex.log_ofReal_mul r (Complex.ne_zero_of_re_pos (re_neg_I_mul_sub_sum_pos p (q t r) S))]
  congr 1; field

theorem extra_pos (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (q : 0 < γ) {t : ℝ} (r : 0 < t) :
    ∀ j ∈ insert k J, 0 < (Function.update τ k (1 / t + t * Complex.I) j).im ∧ 0 ≤ Function.update a k (γ / t ^ 2) j := fun j m => by
  by_cases e : j = k
  · simp [e, r]; positivity
  · simp_all

theorem tends_extra (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (q : 0 < γ) (n : k ∉ J) : Tends (fun t => heavy (insert k J)
    (Function.update τ k (1 / t + t * Complex.I)) (Function.update a k (γ / t ^ 2)) (Complex.I + γ / t) + const (Real.log t)) (extra J τ a k γ) := by
  refine ⟨fun r => .add (.heavy (extra_pos p q r) (by simp)) (.const _) (by simp), by simp, fun S => ?_⟩
  let u (t : ℝ) : ℂ := t * Complex.I - if k ∈ S then 0 else 1
  refine tendsto_of_eq (fun t => (heavy J τ a (Complex.I + γ * u t / (1 + t * u t))).log S + ((1 + t * u t).log + if k ∈ S then 0 else -(π * Complex.I)))
    (((continuousAt_log_heavy p ?_ S).comp' (by fun_prop (disch := simp))).add (.add (.clog (by fun_prop) (by simp)) continuousAt_const)) ?_ fun t r => ?_
  iterate 2 · by_cases m : k ∈ S <;> simp [u, m, sub_eq_add_neg]
  have := Complex.ofReal_ne_zero.2 r.ne'
  have i : 0 < (1 + t * u t).im := by by_cases m : k ∈ S <;> simp [u, m, r]
  have ne := (ne_of_im i).1
  have e (τ a κ) := (faces_heavy_insert (G := 0) (J := J) (k := k) (τ := τ) (a := a) (κ := κ) (by simpa)).log S
  simp only [zero_add] at e
  simp only [add_log, e, const_log, heavy_update_of_notMem n, Function.update_self]
  split <;> rename_i m
  · rw [show 1 / t + t * Complex.I = (1 + t * u t) / t by simp [u, m]; field, add_assoc, add_comm _ (Real.log t : ℂ),
      ← Complex.log_ofReal_mul r (by simp [*]), mul_div_cancel₀ _ this, add_zero]
    congr 3; push_cast; grind
  · rw [← neg_sub _ (1 : ℂ), show 1 / t + t * Complex.I - 1 = (1 + t * u t) / t by simp [u, m]; field, add_assoc, add_comm _ (Real.log t : ℂ),
      ← Complex.log_ofReal_mul r (by simp [*]), mul_neg, mul_div_cancel₀ _ this]
    congr 1
    · congr 2; push_cast; grind
    · rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos i]; push_cast; ring

variable [Fintype I] (K : Conditions I C)

theorem Tends.mass (H : Tends f F) (S E) : Tendsto (fun t => (K.at (f t) S).mass E) (𝓝[>] 0) (𝓝 ((K.at F S).mass E)) := tendsto_mass K (H.stable S) (H.on S) E
theorem Tends.Z (H : Tends f F) (S E) : Tendsto (fun t => (K.at (f t) S).Z E) (𝓝[>] 0) (𝓝 ((K.at F S).Z E)) := tendsto_Z K (H.stable S) (H.on S) E
theorem Tends.χ (H : Tends f F) (S θ E) : Tendsto (fun t => (K.at (f t) S).χ θ E) (𝓝[>] 0) (𝓝 ((K.at F S).χ θ E)) := tendsto_χ K (H.stable S) (H.on S) θ E

theorem Tends.moves (H : Tends f F) (h : F.IsBlockProduct) (S) {η : ℝ} (p : 0 < η) : ∀ᶠ t in 𝓝[>] 0, Moves (K.at F S) (K.at (f t) S) (-η) η := by
  filter_upwards [(tendsto_pi_nhds.2 fun T => tendsto_sub_nhds_zero_iff.2 (H.log T)).eventually ((h.good K S).near η p), H.stable S] with t m s
  rw [show tilt (F.on S) (fun T => (f t).log T - F.log T) = (f t).on S by funext T; simp [tilt, Form.on, H.coins, ← exp_add]] at m
  exact m s

theorem Weak.le_insert (H : Weak G) (p : ∀ j ∈ insert k J, 0 < (τ j).im ∧ 0 ≤ a j) (q : 0 < κ.im) (d : Disjoint G.coins (insert k J)) (n : k ∉ J)
    {S} (nS : k ∉ S) : K.at (G + heavy (insert k J) τ a κ) S ≤
      K.at (G + heavy J τ a κ) S + rot (τ k).log (K.at (G + heavy J τ a (κ - a k / τ k) + delta {k}) S) := by
  obtain ⟨pk, pJ⟩ := forall_mem_insert .. |>.1 p
  obtain ⟨nG, dJ⟩ := disjoint_insert_right.1 d
  obtain ⟨q₁, q₀⟩ := im_face_pos pk q
  wlog h : G.IsBlockProduct generalizing G with W
  · obtain ⟨f, H⟩ := H
    have W := eventually_nhdsWithin_of_forall (a := (0 : ℝ)) (s := Set.Ioi 0) fun t r =>
      W (H.heavy r).weak (by rwa [H.coins]) (by rwa [H.coins]) (by rwa [H.coins]) (H.heavy r)
    have x := H.add (IsBlockProduct.heavy p q).tends d
    have y := H.add (IsBlockProduct.heavy pJ q).tends dJ
    have z := H.add (IsBlockProduct.heavy pJ q₁).tends dJ
    have s : ∀ᶠ t in 𝓝[>] 0, ((f t + heavy J τ a (κ - a k / τ k) + delta {k}).on S).IsStable := eventually_nhdsWithin_of_forall fun t r =>
      stable_on (stable_add (z.heavy r).stable (stable_delta _) (by simp [H.coins, n, nG])) S
    have z := tendsto_on (f := fun t => f t + heavy J τ a (κ - a k / τ k) + delta {k}) (F := G + heavy J τ a (κ - a k / τ k) + delta {k})
      (by simp [H.coins]) (fun T => (z.log T).add tendsto_const_nhds) S
    exact ⟨fun E => tendsto_nhds_unique_of_eventuallyEq (x.Z K S E) ((y.Z K S E).add ((tendsto_Z K s z E).const_mul _)) (W.mono fun _ l => l.1 E),
      fun θ E => le_of_tendsto_of_tendsto (x.χ K S θ E) ((y.χ K S θ E).add ((tendsto_χ K s z _ E).const_mul _)) (W.mono fun _ l => l.2 θ E)⟩
  have g (κ : ℂ) (q : 0 < κ.im) := (h.add (.heavy pJ q) dJ).good K
  have top := (h.add (.heavy p q) d).good K
  obtain ⟨β, ⟨_, _⟩, T⟩ := turns_faces pk q
  obtain ⟨β', ⟨_, _⟩, T'⟩ := turns_lead pk q
  obtain ⟨_, _, P⟩ := pencil_of_good pJ g S
  have m (S) := (mass_le_mass_heavy_insert p q (h.good K) d n g T (by linarith) le_rfl (by linarith) S).2.1.trans (rot_moves _ _)
  have m' := m (insert k S)
  rw [at_congr K (S := insert k S) (T := S) (by simp +contextual)] at m'
  have x := (faces_heavy_insert (by simp [n, nG])).le K top.stable S
  have y := Faces.le K (k := k) (F₁ := G + heavy J τ a (κ - a k / τ k)) (F₀ := G + heavy J τ a (κ - a k / τ k) + const (-(π * Complex.I)))
    ⟨by simp [n, nG], by simp, by simp, fun S => by split <;> simp [*]⟩ (stable_add (g _ q₁).stable (stable_delta {k}) (by simp [n, nG])) S
  simp only [at_add_const K (g _ q₁).stable, at_add_const K (g _ q₀).stable, erase_eq_of_notMem nS] at x y
  refine HasCuts.le (σ := K.at _ _) (top S).cuts (.add ((m S).trans (P.moves T')).mono ?_) fun E => ?_
  · refine (((Moves.add (a := -π - (τ k).log.im) (b := β - (τ k).log.im) ?_ m'.mono).le y).trans (moves_rot _ _)).mono
    exact ((m S).trans (moves_rot _ _)).mono (by simp; linarith) (by simp; linarith)
  obtain ⟨u, v, w⟩ := ne_of_im pk.1
  simp only [x.1, y.1, add_Z, rot_Z, P.Z_eq q, P.Z_eq q₀, P.Z_eq q₁, Complex.exp_log u, Complex.exp_log w, Complex.exp_neg_pi_mul_I]
  field

theorem Weak.mass_extra_le (H : Weak G) (p : ∀ k ∈ J, 0 < (τ k).im ∧ 0 ≤ a k) (q : 0 < γ) (d : Disjoint G.coins (insert k J)) (n : k ∉ J) {S} (nS : k ∉ S) {E}
    (z : ∀ v : Weight I, v.IsStable → (K.σ ((delta {k}).weight.mul v {k})).mass E = 0) :
    (K.at (G + extra J τ a k γ) S).mass E ≤ γ * (K.at (G + plain J τ) S).mass E := by
  obtain ⟨nG, dJ⟩ := disjoint_insert_right.1 d
  have s := stable_add H.stable (plain_eq_heavy_zero_I (J := J) (τ := τ) ▸ isStable_weight_heavy (by simp +contextual [p]) (by simp) : (plain J τ).weight.IsStable) dJ
  obtain ⟨f, H⟩ := H
  refine (le_of_tendsto_of_tendsto ((H.add (tends_extra p q n) d).mass K S E) ((H.add (tends_plain p (x := Complex.I) (y := γ) (by simp)
    (.inr (by simp [q.ne']))) (by simpa)).mass K S E) (eventually_nhdsWithin_of_forall fun t r => ?_)).trans_eq ?_
  swap; · simp [← add_assoc, at_add_const K s, Complex.log_re, exp_log q]
  have x := extra_pos (k := k) p q r
  have y : 0 < (Complex.I + γ / t).im := by simp
  rw [← H.coins t] at d dJ nG
  have l := mass_mono ((H.heavy r).weak.le_insert K x y d n nS) E
  have z := z _ (stable_on ((H.heavy r).add (.heavy p (im_face_pos (x k (by simp)) y).1) dJ).stable (S \ {k}))
  rw [add_mass, rot_mass, heavy_update_of_notMem n, heavy_update_of_notMem n, add_comm _ (delta _), Conditions.at.eq_1 K (delta _ + _), on_add _ (by simp [n, nG]), delta_coins, z,
    mul_zero, add_zero] at l
  simp only [← add_assoc, at_add_const K ((H.heavy r).add (.heavy x y) d).stable, at_add_const K ((H.heavy r).add (.heavy p y) dJ).stable, rot_mass]
  gcongr

end SteinbergForms.Descent.Angle
