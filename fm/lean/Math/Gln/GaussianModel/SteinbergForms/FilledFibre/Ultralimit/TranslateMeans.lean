import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Saturation

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (volume std)

namespace Limit
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {θ : ℝ}

theorem exists_act_ball {M : K.Mod ι} (w : M ≲ ball 0) : ∃ B : K.Map ι ι, B.act (ball 0) = M :=
  let ⟨a, _, e⟩ := exists_act_lat (core_eq_bot w) rfl
  let ⟨p, _, _, h⟩ := exists_proj_act (ball 0) (span M)
  ⟨a.comp p, by rw [act_comp, h, inf_comm]; exact e⟩

theorem len_add_kernel {f : K.Map ι κ} {L M} (l : f.act L ≤ M) (θ) :
    len (f.act L) (twist θ M) + len (L ⊓ f.submodulePreimage (twist θ M)) (twist θ L) = len L (twist θ L) := by
  rw [FilledFibreForms.len_act_eq _ _ _ (by within), ← len_eq_of_le_right L (act_le_iff.1 (by simpa))]

end Limit

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type} (V : ValuedPow 𝒰 1 K)
  [IsScaled V] {D E F : Divisor n} {a b : I → X → Bop K} {φ : I → X → X}

theorem Limit.len_add_len_le {x y : Bop K} {s t θ : ℝ} (a : Deep (-s) x) (b : Deep (-t) y) (c : Deep (θ - s - t) (x * y)) (p : 0 ≤ θ) :
    x.len (θ - s) + y.len (θ - t) ≤ θ := by
  rw [Bop.deep_iff] at a b c
  have h := len_add_kernel a θ
  have k : twist t y.lattice ≤ ball 0 ⊓ (Bop.val x).submodulePreimage (twist θ (ball (-s))) := le_inf (by simpa [twist_le_iff]) <| act_le_iff.1 <| by
    grw [act_twist, ← Bop.lattice_mul, c]; simp [sub_eq_add_neg]
  replace k := len_mono_left k (ball θ)
  rw [len_twist_left _ _ _ (y.lattice_within_ball _)] at k
  simp [len_ball_ball p, neg_add_eq_sub, ← sub_eq_add_neg] at h k
  exact le_of_le_of_eq (add_le_add_right k _) h

theorem Limit.len_power_mul (r t : ℝ) (x : Bop K) : ((Bop.power K r).1 * x).len t = x.len (t - r) := by
  rw [Bop.len, FilledFibreForms.lattice_power_mul, len_twist_left _ _ _ (x.lattice_within_ball _), twist_ball, neg_add_eq_sub]; rfl

namespace RegularFormGerms.Fine
variable {Z : RegularFormGerms n K 𝒰 X Λ}

theorem map₂ (f : Bop K → Bop K → Bop K) (o : ∀ {S x y}, x.On S → y.On S → (f x y).On S)
    (l : ∀ {x y}, Limited 𝒰 x → Limited 𝒰 y → Limited 𝒰 fun i => f (x i) (y i)) : Z.Fine a → Z.Fine b → Z.Fine fun i x => f (a i x) (b i x)
  | ⟨⟨_, s, p⟩, q, W, r⟩, ⟨⟨_, s', p'⟩, q', W', r'⟩ => by
    classical exact ⟨⟨_, s.union s', fun i x => o (On.inl (p i x)) (On.inr (p' i x))⟩, fun i x => o (q i x) (q' i x), W ⊔ W', fun x m =>
      l (r x (Z.pts_anti le_sup_left m)) (r' x (Z.pts_anti le_sup_right m))⟩

protected theorem mul : Z.Fine a → Z.Fine b → Z.Fine (a * b) := map₂ (· * ·) .mul .mul
protected theorem sub : Z.Fine a → Z.Fine b → Z.Fine (a - b) := map₂ (· - ·) .sub .sub

end RegularFormGerms.Fine

namespace Stages
variable {Z : Stages n K 𝒰 X Λ} {v w : Λ}

theorem value_eq (h : Z.Fine a) (k : Z.Fine b) (e : ∀ j, limFun V (a - b) (Z.point v j) = 0) : Z.value V v a = Z.value V v b := by
  have : Z.value V v (a - b) = 0 :=
    norm_le_zero_iff.1 <| Bop.norm_le_of_forall le_rfl fun t _ => Bop.deep_iff.1 (Z.deep_value V (h.sub k) fun j => e j ▸ .zero)
  simpa [this] using Z.value_add V v (h.sub k) k

structure Twigs.Moves (T : Z.Twigs) (v w : Λ) (φ : I → X → X) : Prop where
  alike : T.Alike v w φ
  mem (W) : ∃ W', ∀ x ∈ Z.pts W', (fun i => φ i (x i)) ∈ Z.pts W

namespace Twigs.Moves
variable {T : Z.Twigs} (M : T.Moves v w φ)
include M

theorem fine : Z.Fine a → Z.Fine fun i => a i ∘ φ i
  | ⟨⟨S, s, o⟩, p, W, l⟩ => ⟨⟨S, s, fun _ _ => o ..⟩, fun _ _ => p .., (M.mem W).imp fun _ h x m => l _ (h x m)⟩

theorem exists_pair {A} {L : V.K.Mod (Fin (Z.dim E))} {θ ε : ℝ} (h : a ∈ Z.regular (F - E)) (c : (Z.toJets V).Carries (Z.value V · a) E F A)
    (l : L ≤ Z.lattice V v E) (k : A.act L ≤ Z.lattice V v F) (p : 0 < θ) (e : 0 < ε) : ∃ x, let y := Z.value V w (fun i => a i ∘ φ i) * x
    Deep (-Z.height v E) x ∧ Deep (-Z.height v F) y ∧ len L (twist θ (Z.lattice V v E)) ≤ Z.unit * volume E * x.len (θ - Z.height v E) + ε ∧
      len (A.act L) (twist θ (Z.lattice V v F)) ≤ Z.unit * volume F * y.len (θ - Z.height v F) + ε := by
  classical
  obtain ⟨B, rfl⟩ := exists_act_ball (l.trans_within ((Z.toJets V).bounded v E))
  let D : Unit ⊕ Unit → _ := Sum.elim (fun _ => E) fun _ => F
  obtain ⟨W, x, y, z⟩ := ((eventually_ge_atTop T.walls).and ((eventually_all.2 fun j => eventually_ge_atTop (D j).support).and (Z.eventually_clear h))).exists
  obtain ⟨s, r, H⟩ := Stages.strong V (D := D) 0 (B := Sum.rec (fun _ => B) fun _ => A.comp B) (make := T.moved M.alike x) (hE := by simp) e (fun _ => p)
    Set.countable_empty y
    (Sum.rec (fun _ => l) fun _ => (act_comp ..).trans_le k) (fun _ _ => z) fun _ G => (congr(Lin.Map.comp $(c.jet v G) B)).trans (by rw [Fintype.sum_unique]; rfl)
  choose L _ _ G _ using H
  let b (j i) := (Set.range (Z.pt w i)).indicator (s j i)
  have deep (j t) (l : t < -Z.height v (D j)) : ∀ᶠ i in 𝒰, ∀ x, Deep t (b j i x) := ((G j).2 t l).mono fun i h x => by
    simp only [b, Set.indicator_apply]; split_ifs with m; exacts [m.choose_spec ▸ h _, .zero]
  have f (j) : Z.Fine (b j) := by
    obtain ⟨S, l, c, o⟩ := (G j).1
    replace o (i x) : (b j i x).On S := by simp only [b, Set.indicator_apply]; split; exacts [o .., .zero]
    exact ⟨⟨S, c, o⟩, fun i x => (o i x).mono l, ∅, fun _ _ => ⟨⟨S, c, fun _ => o ..⟩, _, (deep j _ (sub_one_lt _)).mono fun _ h => h _⟩⟩
  have d (j) := Z.deep_value V (v := w) (f j) fun u => deep_limitBoundedOperator V fun t l => (deep j t l).mono fun _ h => h _
  replace L (j) := ge_of_tendsto (by simpa [b] using ((Z.tendsto_len_value V w (f j) (θ - Z.height v (D j))).const_mul (Z.unit * volume (D j))).add_const ε) (L j)
  have J {D L} (l : L ≤ Z.lattice V v D) := ((T.source V).vertex v).len_eq_jet (M := L) θ (.of_le (l.trans ((T.source V).lattice_eq v D).ge))
  simp only [Source.lattice_eq] at J
  refine ⟨Z.value V w (b (.inl ())), ?_⟩
  rw [← Z.value_mul V w (M.fine (Z.fine h)) (f _), value_eq V ((M.fine (Z.fine h)).mul (f _)) (f (.inr ())) fun j =>
    limitBoundedOperator_of_null V (by simpa [b] using r () _ ⟨j, rfl⟩)]
  exact ⟨d (.inl ()), d (.inr ()), (J l).trans_le (L (.inl ())), (J k).trans_le (by rw [← act_comp B]; exact L (.inr ()))⟩

theorem exists_scaled (h : a ∈ Z.regular D) (r : ℝ) : ∃ b ∈ Z.regular D, (∀ v, Z.value V v b = (Bop.power V.K r).1 * Z.value V v a) ∧
    Z.value V w (fun i => b i ∘ φ i) = (Bop.power V.K r).1 * Z.value V w fun i => a i ∘ φ i := by
  obtain ⟨c, m, k⟩ := Z.exists_const V (Bop.on_power _ r)
  refine ⟨(fun i _ => c i) * a, by simpa using Z.mul_mem m h, fun v => by rw [Z.value_mul V v (Z.fine m) (Z.fine h), value_const, k], ?_⟩
  rw [← k, ← Z.value_const V w, ← Z.value_mul V w (Z.fine m) (M.fine (Z.fine h))]; simp only [Pi.mul_def, Function.comp_def]

theorem len_of_deep {θ : ℝ} (h : a ∈ Z.regular D) (d : Deep (-Z.height v D) (Z.value V v a))
    (d' : Deep (-Z.height v D) (Z.value V w fun i => a i ∘ φ i)) (p : 0 < θ) :
    (Z.value V w fun i => a i ∘ φ i).len (θ - Z.height v D) = (Z.value V v a).len (θ - Z.height v D) := by
  have o := off V (Z.fine h).off
  have val : Z.val V (limFun V a) = (Z.value V · a) := funext fun _ => Z.val_eq V h .rfl
  have i := ((((T.source V).vertex v).vanishes_iff_value (t := 0) (Z.isForm V h) o).2 (by simpa [val] using Bop.deep_iff.1 d)).integral
  set x := (Z.value V v a).len (θ - Z.height v D)
  set y := (Z.value V w fun i => a i ∘ φ i).len (θ - Z.height v D)
  have δ : ((T.source V).list v).depth D θ (limFun V a) = x := (((T.source V).vertex v).depth_eq_value i o θ).trans (by simp [val, x, Bop.len])
  have H (E) : volume E * x ≤ volume (D + E) * y ∧ volume E * y ≤ volume (D + E) * x := by
    have e := (add_sub_cancel_right D E).symm
    have c : (Z.toJets V).Carries (Z.value V · a) E (D + E) ((T.source V).act E (D + E) (limFun V a)) := val ▸ (T.source V).carries (e ▸ i.mem) o
    have l := (c.act_le (v := v) (t := 0) (by simpa using d)).trans_eq (twist_zero _)
    have lo := ((T.source V).vertex v).le_len_act (e ▸ i) o θ
    have hi := ((T.source V).vertex v).len_act_le (e ▸ i) o θ
    simp only [← e, δ, Source.lattice_eq, (T.source V).frames.rk_frame] at lo hi
    constructor <;> refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun ε q => ?_) Z.unit_pos
    · obtain ⟨u, b, -, -, k⟩ := M.exists_pair V (e ▸ h) c le_rfl l p q
      have := mul_le_mul_of_nonneg_left (b.len_mul_right (t := θ - Z.height v D) (θ := θ - Z.height v (D + E)) (Z.value V w fun i => a i ∘ φ i)
        (by rw [map_add]; linarith)) (mul_nonneg Z.unit_pos.le (Divisor.volume_nonneg (D + E)))
      linarith
    · obtain ⟨b, m, f, g⟩ := M.exists_scaled V h (-θ)
      have C := Jets.Carries.const (Y := Z.toJets V) (D := D + E) (Bop.on_power _ (-θ))
      obtain ⟨u, b, z, k, -⟩ := M.exists_pair V (L := Z.lattice V v E ⊓ ((T.source V).act E (D + E) (limFun V a)).submodulePreimage (twist θ (Z.lattice V v _)))
        (e ▸ m)
        (by simp only [f]; exact C.comp c) inf_le_left (by
          rw [act_comp]
          exact (act_mono _ (act_le_iff.2 inf_le_right)).trans ((act_twist ..).trans_le (twist_le_iff.2 (C.act_le (by simpa using .power _))))) p q
      have s := len_add_kernel l θ
      rw [len_twist_self _ p.le ((Z.toJets V).bounded v E), ((Z.toJets V).comm v E).span_eq, span_lat, (Z.toJets V).rk_proj] at s
      rw [g, mul_assoc, Bop.deep_iff, FilledFibreForms.lattice_power_mul, twist_le_iff, twist_ball, ← Bop.deep_iff, map_add] at z
      have := mul_le_mul_of_nonneg_left (len_add_len_le d' b z.mono p.le) (mul_nonneg Z.unit_pos.le (Divisor.volume_nonneg E))
      dsimp only at s; linarith
  have A := Divisor.ample_std (n := n)
  have k {x y} (h : ∀ E, volume E * x ≤ volume (D + E) * y) : x ≤ y := one_mul y ▸ ge_of_tendsto ((A.tendsto_volume D).mul_const y)
    ((eventually_gt_atTop 0).mono fun t p => by rw [div_mul_eq_mul_div, le_div_iff₀' (A.smul p).volume_pos]; exact h _)
  exact (k (H · |>.2)).antisymm (k (H · |>.1))

theorem len_eq (h : a ∈ Z.regular D) (t) : (Z.value V w fun i => a i ∘ φ i).len t = (Z.value V v a).len t := by
  have e (x : Bop V.K) : ∀ᶠ r in atTop, Deep (-Z.height v D) ((Bop.power V.K r).1 * x) :=
    let ⟨s, d⟩ := x.exists_deep; (eventually_ge_atTop (-Z.height v D - s)).mono fun r _ => (Deep.power r).mul d
  obtain ⟨r, x, y, p⟩ := ((e (Z.value V v a)).and ((e (Z.value V w fun i => a i ∘ φ i)).and (eventually_gt_atTop (-t - Z.height v D)))).exists
  obtain ⟨b, m, f, g⟩ := M.exists_scaled V h r
  simpa [f, g, len_power_mul] using M.len_of_deep V (θ := t + r + Z.height v D) m (f v ▸ x) (g ▸ y) (by linarith)

theorem mean_eq (h : a ∈ Z.regular D) (s t) :
    (Z.mean w fun x => lenIn s t (limFun V a fun i => φ i (x i))) = Z.mean v fun x => lenIn s t (limFun V a x) :=
  (Z.lenIn_value V w (M.fine (Z.fine h)) s t).symm.trans (by rw [← Z.lenIn_value V v (Z.fine h)]; simp only [lenIn_eq_max, M.len_eq V h])

end Twigs.Moves
end Stages
end SteinbergForms.Filling
