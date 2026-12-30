import Gln.GaussianModel.SteinbergForms.Canonical.Langton.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.MarkovInequality

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter

variable {σ I : Type} {l : Filter I}

def Tiny (l : Filter I) (f : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε

namespace Tiny
variable {f g : I → ℝ}

theorem mono (h : Tiny l g) (u : ∀ i, f i ≤ g i) : Tiny l f := fun ε p => (h ε p).mono fun i => (u i).trans
theorem zero (u : ∀ i, f i ≤ 0) : Tiny l f := fun _ p => .of_forall fun i => (u i).trans p.le

theorem add (h : Tiny l f) (k : Tiny l g) : Tiny l fun i => f i + g i := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i a b; linarith

theorem mul (h : Tiny l f) {c : ℝ} (q : 0 ≤ c) : Tiny l fun i => c * f i := fun _ p =>
  have ⟨θ, a, b⟩ := exists_pos_mul_lt p c
  (h θ a).mono fun i u => by dsimp only; grw [u]; exact b.le

theorem sum {ι : Type} {s : Finset ι} {f : ι → I → ℝ} (h : ∀ a ∈ s, Tiny l (f a)) : Tiny l fun i => ∑ a ∈ s, f a i :=
  (Finset.sum_induction f (Tiny l) (fun _ _ => add) (zero fun _ => le_rfl) h).mono (by simp)

end Tiny

theorem exists_best {α : Type*} [Inhabited α] (l : Ultrafilter I) (f : α → I → ℝ) (M) {ε} (p : 0 < ε) (z : ∀ a i, 0 ≤ f a i) (h : ∀ a, Tiny l (f a · - M)) :
    ∃ a, ∀ b, Tiny l fun i => f b i - f a i - ε := by
  by_contra! n
  have e (k : ℕ) : ∃ a, ∀ᶠ i in l, k * ε ≤ f a i := by
    induction k with
    | zero => simp [z]
    | succ k r =>
      obtain ⟨a, u⟩ := r
      refine (n a).imp fun b n => (l.em _).resolve_right fun v => n fun θ q => ?_
      filter_upwards [u, v] with i u v; push_cast at v; linarith
  obtain ⟨k, u⟩ := exists_nat_gt ((M + 1) / ε)
  obtain ⟨a, v⟩ := e k
  obtain ⟨i, x, y⟩ := (v.and (h a 1 one_pos)).exists
  rw [div_lt_iff₀ p] at u; linarith

theorem steps {P : ℝ → Prop} {a b c : ℝ} (n : ℕ) (p : 0 < c) (u : a ≤ b) (h : ∀ t w, a ≤ t → 0 ≤ w → t + w ≤ b → n * w ≤ c → P t → P (t + w)) (z : P a) : P b := by
  obtain ⟨N, v⟩ := exists_nat_gt (n * (b - a) / c)
  have d := sub_nonneg.2 u
  have q : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) v
  have (k : ℕ) (m : k ≤ N) : P (a + k * ((b - a) / N)) := by
    induction k with
    | zero => simpa
    | succ k i =>
      rw [Nat.cast_succ, add_one_mul, ← add_assoc]
      refine h _ _ (le_add_of_nonneg_right (by positivity)) (by positivity) ?_ ?_ (i (by omega))
      · grw [add_assoc, ← add_one_mul, ← Nat.cast_add_one, m, mul_div_cancel₀ _ q.ne', add_sub_cancel]
      · rw [← mul_div_assoc, div_le_comm₀ q p]; exact v.le
  simpa [mul_div_cancel₀ _ q.ne'] using this N le_rfl

section
variable {𝔅 : Bundles σ} (K : Theory 𝔅) {F G H A B : Cx 𝔅} (f : F ⟶ G) (g : G ⟶ H) (x : A ⟶ B)

theorem twist_cut {w N} (s : Sec 𝔅 w N) (j u) : (K.cut s).twist j u = (K.twist j u).cut s := K.cut_tensor s
theorem twist_tw (j t k u) : (K.tw j t).twist k u = (K.twist k u).tw j t := K.tw_tensor j t
theorem twist_eq (j u) : K.twist j u = (K.twist 0 u).tw j 0 := by simp [tw, ← Pi.zero_def]
theorem h_shift (j) : K.h (F.shift j) = (K.tw j 0).h F := K.ρ_shiftMap (𝟙 F) j
theorem h_tensor : K.h (F ⊠ A) = (K.tensor A).h F := by simp [tensor_ρ]
theorem sylvester : K.ρ f + K.ρ g ≤ K.h G + K.ρ (f ≫ g) := by simpa using K.frobenius f (𝟙 _) g
theorem h_le_cone : K.h G ≤ K.ρ f + K.h (cone f) := by linarith [K.h_cone f, (K.tw 1 0).le_source f]

theorem h_le_fibre : K.h F ≤ K.ρ f + (K.tw (-1) 0).h (cone f) := by
  have := (K.tw (-1) 0).h_cone f
  simp at this; linarith [(K.tw (-1) 0).le_target f]

theorem h_cone_le : K.h (cone f) ≤ K.ρ (toMappingCone f) + (K.tw 1 0).h F := by linarith [K.h_cone f, K.exact (exact_cokernel₂ f), (K.tw 1 0).nonneg f]

theorem ρ_fib (v : H ⟶ fib f) : K.ρ v ≤ K.ρ (v ≫ ker f) + (K.tw (-1) 0).h G := by
  grw [← h_shift, ← K.le_source (inl (fibre f))]; simpa using K.ghost (exact_glue (fibre f)) v (𝟙 _)

theorem tensor_fib : K.tensor (fib f) = (K.tensor (cone f)).tw (-1) 0 := by
  rw [← tensor_shift]
  exact K.tensor_like { e := .refl _, s := Sum.elim (-1) 1, line _ := rfl, deg := by rintro (i | i) <;> simp, d := by rintro (i | i) (j | j) <;> simp }

variable {K} {w m : ℝ} {u : σ → ℝ} {n : ℕ} {s : Sec 𝔅 w 1} (v : ∀ (K : Theory 𝔅) F, K.rank (𝟙 F) s ≤ (K.twist 0 u).h F)

theorem h_cut_le (j t) : ((K.cut s).tw j t).h F ≤ (K.tw (j + 1) t).h F + (K.tw j (t + w)).h F := by simpa using ((K.tw j t).tri_cut s).trd.ρ_le (𝟙 F)

include v

theorem h_succ_le (z : Nil s n K) (p : 0 ≤ m) (h : ∀ k ≤ n, ((K.twist 0 u).tw k (-k * w)).h F ≤ m) : (K.tw 0 w).h F ≤ 3 ^ n * m := by
  induction n generalizing K m with
  | zero => exact (z.tw _ _ _).trans (by simpa)
  | succ n r =>
    have a := r ((Cuts.refl z).tw 0 (-w)) (add_nonneg p p) fun k l => by
      grw [twist_tw, twist_cut, tw_tw, h_cut_le]
      refine add_le_add (le_of_eq_of_le ?_ (h (k + 1) (by omega))) (le_of_eq_of_le ?_ (h k (by omega))) <;> congr 2 <;> push_cast <;> ring
    have b := (v K F).trans (by simpa using h 0 : _ ≤ m)
    simp [h_cut, corank] at a
    rw [pow_succ]; linarith [(K.tw 1 0).nullity_nonneg (𝟙 F) s, le_mul_of_one_le_left p (one_le_pow₀ (n := n) (a := (3 : ℝ)) (by simp))]

theorem h_pred_le (z : Nil s n K) (p : 0 ≤ m) (h : ∀ k ≤ n, ((K.twist 0 u).tw (-k) (k * w)).h F ≤ m) : K.h F ≤ 3 ^ n * m := by
  induction n generalizing K m with
  | zero => exact (z _).trans (by simpa)
  | succ n r =>
    have a := r ((Cuts.refl z).tw (-1) 0) (add_nonneg p p) fun k l => by
      grw [twist_tw, twist_cut, tw_tw, h_cut_le]
      refine add_le_add (le_of_eq_of_le ?_ (h k (by omega))) (le_of_eq_of_le ?_ (h (k + 1) (by omega))) <;> congr 2 <;> push_cast <;> ring
    have b := (v K F).trans (by simpa using h 0 : _ ≤ m)
    rw [← tw_cut, h_cut] at a; simp [nullity] at a
    rw [pow_succ]; linarith [(K.tw (-1) 0).corank_nonneg (𝟙 F) s, le_mul_of_one_le_left p (one_le_pow₀ (n := n) (a := (3 : ℝ)) (by simp))]

end

variable {𝔅 : I → Bundles σ} {K : ∀ i, Theory (𝔅 i)} {E F G : ∀ i, Cx (𝔅 i)} {j k : ℤ} {t t' T T' w r m : ℝ} {u : σ → ℝ} {n : ℕ}

section
variable (l K E)
abbrev Gone (j : ℤ) (t : ℝ) : Prop := Tiny l fun i => ((K i).tw j t).h (E i)
def Low (j : ℤ) (T : ℝ) : Prop := ∀ k t, j < k → T ≤ t → Gone l K E k t
def High (j : ℤ) (T : ℝ) : Prop := ∀ k t, k < j → t ≤ T → Gone l K E k t
end

theorem Low.gone (h : Low l K E j T) (a : j < k := by omega) (b : T ≤ t := by linarith) : Gone l K E k t := h _ _ a b
theorem High.gone (h : High l K E j T) (a : k < j := by omega) (b : t ≤ T := by linarith) : Gone l K E k t := h _ _ a b
theorem Low.mono (h : Low l K E j T) (b : T ≤ T' := by linarith) : Low l K E j T' := fun _ _ _ _ => h.gone
theorem High.mono (h : High l K E j T) (b : T' ≤ T := by linarith) : High l K E j T' := fun _ _ _ _ => h.gone

namespace Gone
variable (f : ∀ i, F i ⟶ G i)

theorem cone (a : Gone l K F (j + 1) t) (b : Gone l K G j t) : Gone l K (fun i => cone (f i)) j t := (a.add b).mono fun i => by
  grw [h_cone_le, le_source]; simp [add_comm]

theorem source (a : Gone l K G j t) (b : Gone l K (fun i => Cx.cone (f i)) (j - 1) t) : Gone l K F j t := (a.add b).mono fun i => by
  grw [h_le_fibre _ (f i), le_target]; simp [sub_eq_add_neg]

variable {s : ∀ i, Sec (𝔅 i) w 1} (z : ∀ i, Nil (s i) n (K i)) (v : ∀ i (K : Theory (𝔅 i)) F, K.rank (𝟙 F) (s i) ≤ (K.twist 0 u).h F)
include z v

theorem succ (h : ∀ k ≤ n, Gone l (fun i => (K i).twist 0 u) E (j + k) (t - k * w)) : Gone l K E j (t + w) :=
  ((Tiny.sum fun k m => h k (Finset.mem_Iic.1 m)).mul (c := 3 ^ n) (by positivity)).mono fun i => by
    refine le_of_eq_of_le (by simp) (h_succ_le (F := E i) (v i) ((z i).tw j t) (Finset.sum_nonneg (by simp)) fun k m => ?_)
    grw [← Finset.single_le_sum (by simp) (Finset.mem_Iic.2 m)]; simp [twist_tw, sub_eq_add_neg]

theorem pred (h : ∀ k ≤ n, Gone l (fun i => (K i).twist 0 u) E (j - k) (t + k * w)) : Gone l K E j t :=
  ((Tiny.sum fun k m => h k (Finset.mem_Iic.1 m)).mul (c := 3 ^ n) (by positivity)).mono fun i =>
    h_pred_le (v i) ((z i).tw j t) (Finset.sum_nonneg (by simp)) fun k m => by
      grw [← Finset.single_le_sum (by simp) (Finset.mem_Iic.2 m)]; simp [twist_tw, sub_eq_add_neg]

end Gone

theorem socle_step {s : ∀ i, Sec (𝔅 i) w 1} (z : ∀ i, Nil (s i) n ((K i).tensor (G i))) (p : 0 ≤ w) (h : High l K G 0 (t + (n + 1) * w))
    (f : ∀ i, F i ⟶ G i) (v : Tiny l fun i => ((K i).tw 0 (t + w)).ρ (f i)) : Tiny l fun i => ((K i).tw 0 t).ρ (f i) := by
  induction n generalizing K F G with
  | zero => exact .zero fun i => (le_target ..).trans (by simpa [Theory.h, ← tw_tensor, tensor_ρ, Theory.comm _ _ (𝟙 (G i)), -tensor_id] using (z i).tw 0 t (𝔅 i).unit)
  | succ n r =>
    let x i := (s i).x ⊡ 𝟙 (G i)
    let g i := 𝟙 (s i).A ⊡ f i
    let c i : NNReal := (Fintype.card (s i).B.ι)⁻¹
    have A (i) (K : Theory (𝔅 i)) {F G} (f : F ⟶ G) : (c i • K).ρ (𝟙 (s i).A ⊡ f) = K.ρ f := by rw [Theory.comm]; simp [c, ρ_source]
    have B (i) (K : Theory (𝔅 i)) {F G} (f : F ⟶ G) : (c i • K).ρ (𝟙 (s i).B ⊡ f) = (K.tw 0 w).ρ f := by rw [Theory.comm]; simp [c, ρ_target]
    have C (i j t) {F} (v : F ⟶ fib (x i)) : (c i • (K i).tw j t).ρ v ≤ (c i • (K i).tw j t).ρ (v ≫ ker _) + ((K i).tw (j + -1) (t + w)).h (G i) :=
      (ρ_fib ..).trans (by rw [Theory.h, ← tensor_id, smul_tw, B]; simp)
    have : 0 ≤ n * w := by positivity
    push_cast at h
    choose y e using fun i => (exact_ker (x i)).lift (ker (g i ≫ x i) ≫ g i) (by simpa using (exact_ker (g i ≫ x i)).null)
    refine (v.add (r (K := fun i => c i • K i) (fun i => ?_) (fun j t a b => ?_) y ?_)).mono fun i => ?_
    · rw [← tensor_like _ (fibLike ..), tensor_tensor, tensor_fib]; exact (Cuts.refl (z i)).tw _ _
    · refine ((h j t a (by linarith)).add (h (j + -1) (t + w) (by omega) (by linarith))).mono fun i => (C ..).trans ?_
      grw [le_target, Theory.h, ← tensor_id, A]
    · refine (v.add (h (0 + -1) (t + w + w) (by omega) (by linarith))).mono fun i => (C ..).trans ?_
      grw [← Theory.congr _ (e i), le_right, A]
    · have a := (c i • (K i).tw 0 t).kernel (exact_ker (g i ≫ x i))
      rw [Theory.congr _ (e i), A] at a
      grw [← a, le_left, le_of_comp _ (f := g i ≫ x i) (g := 𝟙 _ ⊡ f i) ((s i).x ⊡ 𝟙 _) (𝟙 _) (by simp [g, x]), B]; simp [add_comm]

variable (K r m) in
structure Tame : Prop where
  nonneg : 0 ≤ r
  pos : 0 < m
  dim : ∃ n : ℕ, (∀ i, (K i).Dim n) ∧ (2 * n + 1) * r ≤ m

def Window.Within (W : Window σ) (r : ℝ) : Prop := ∀ p ∈ W, ∀ s, |p.2 s| ≤ r

namespace Tame
variable (H : Tame K r m)
include H

theorem twist (j u) : Tame (fun i => (K i).twist j u) r m := ⟨H.1, H.2, H.3.imp fun _ h => ⟨fun i => (h.1 i).tensor _, h.2⟩⟩

theorem sides (b : ∀ s, |u s| ≤ r) : (Low l K E j T → Low l (fun i => (K i).twist 0 u) E j (T + m)) ∧
    (High l K E j T → High l (fun i => (K i).twist 0 u) E j (T - m)) := by
  obtain ⟨p, -, n, d, e⟩ := H
  choose s z v using fun i => show ((K i).twist 0 u).Dim n from (d i).tensor _
  have c a : r - u a ∈ Set.Icc 0 (2 * r) := by have := abs_le.1 (b a); constructor <;> linarith
  have g {k t} (h : Gone l K E k (r + t)) : Gone l (fun i => ((K i).twist 0 u).twist 0 fun a => r - u a) E k t := by
    simpa [Gone, tw, Pi.add_def] using h
  have q {k : ℕ} (h : k ≤ n) : k * r ≤ n * r := by gcongr
  exact ⟨fun h k t _ _ => sub_add_cancel t (2 * r) ▸ Gone.succ (z · _ _ c) (v · _ _ c) fun _ x => have := q x; g h.gone,
    fun h k t _ _ => Gone.pred (z · _ _ c) (v · _ _ c) fun _ x => have := q x; g h.gone⟩

theorem low (h : Low l K E j T) (b : ∀ s, |u s| ≤ r) : Low l (fun i => (K i).twist 0 u) E j (T + m) := (H.sides b).1 h
theorem high (h : High l K E j T) (b : ∀ s, |u s| ≤ r) : High l (fun i => (K i).twist 0 u) E j (T - m) := (H.sides b).2 h

theorem bound_extends_of_vanishing (h : Low l K E 0 T) (v : Gone l K E 0 t) (a : T < t := by linarith) : Low l K E (-1) t := fun k t' _ b => by
  obtain rfl | _ := eq_or_ne k 0; swap; exact h.gone
  obtain ⟨n, d, -⟩ := H.dim
  refine steps n (sub_pos.2 a) b (fun t w _ p _ _ v => ?_) v
  choose s z e using fun i => d i w 0 fun _ => ⟨le_rfl, p⟩
  refine Gone.succ z e fun k x => ?_
  obtain rfl | _ := eq_or_ne k 0; simpa
  have : k * w ≤ n * w := by gcongr
  simp only [twist_zero]; exact h.gone

theorem socle (h : High l K G 0 T) {f : ∀ i, F i ⟶ G i} (v : Tiny l fun i => ((K i).tw 0 t').ρ (f i)) (t) (a : t' < T := by linarith)
    (b : t ≤ t' := by linarith) : Tiny l fun i => ((K i).tw 0 t).ρ (f i) := by
  obtain ⟨n, d, -⟩ := H.dim
  contrapose v
  refine steps (P := fun t => ¬Tiny l fun i => ((K i).tw 0 t).ρ (f i)) (n + 1) (sub_pos.2 a) b (fun t w _ p _ e => mt ?_) v
  choose s z using fun i => ((d i).tensor (G i)).exists p
  push_cast at e
  exact socle_step z p h.mono f

theorem earlier (h : High l K E 0 T) (v : Gone l K E 0 t) (a : t < T := by linarith) : High l K E 1 t := fun k t' _ b => by
  obtain rfl | _ := eq_or_ne k 0; exacts [H.socle h v t', h.gone]

variable {W : Window σ} (b : W.Within r)
include b

theorem size (h : Low l K E j (-m)) (v : High l K E k m) (e : ∀ p ∈ W, j < p.1 ∨ p.1 < k := by intros; omega) :
    Tiny l fun i => size (K i) W (𝟙 (E i)) := .sum fun p x => by
  simp only [twist_eq _ p.1]
  exact (e p x).elim (fun _ => (H.low h (b p x)).gone) fun _ => (H.high v (b p x)).gone

theorem defect (h : Low l K E 0 (-m)) (v : High l K E 0 m) : Tiny l fun i => defect (K i) W (E i) :=
  H.size (fun p x => b p (Finset.mem_filter.1 x).1) h v fun _ x => (Finset.mem_filter.1 x).2.symm.lt_or_gt

end Tame

variable (l K m) in
structure IsCut (j : ℤ) (T : ℝ) (f : ∀ i, F i ⟶ G i) : Prop where
  low : Low l K F j (T + m)
  low' : Low l K F (j + 1) (T - 20 * m)
  high : High l K (fun i => cone (f i)) (j + 1) (T - m)
  high' : High l K (fun i => cone (f i)) j (T + 20 * m)

abbrev late : Filter ℕ := hyperfilter ℕ

def HasCuts {𝔅 : Bundles σ} (K : Theory 𝔅) (m : ℝ) : Prop :=
  ∀ j T (E : ℕ → Cx 𝔅), ∃ (A : ℕ → Cx 𝔅) (f : ∀ i, A i ⟶ E i), IsCut late (fun _ => K) m j T f

end SteinbergForms.Canonical.Langton
