import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand.Variety
open Submodule (span subset_span)
open scoped Pointwise

variable {K F E I ι : Type} [OpField K] [OpField F] [Consts K F] [VField E] {θ θ' ε ε' : ℝ}

def Thin (θ ε : ℝ) (S : Set E) : Prop := ∃ e : E, ‖e‖ ≤ ε ∧ ∀ a ∈ S, ∃ b, rks θ (a - e * b) ≤ 0

theorem thin_single (l : θ' < θ) (a : E) : Thin θ' (rks θ a) {a} :=
  let ⟨c, s⟩ := exists_splits θ a; ⟨a * c, s.rank_left.le, by rintro _ rfl; exact ⟨_, (rks_eq_zero ((EReal.coe_lt_coe l).trans_le s.rest)).le⟩⟩

namespace Thin
variable {S T : Set E}

theorem mono (l : θ' ≤ θ) (k : ε ≤ ε') (s : T ⊆ S) : Thin θ ε S → Thin θ' ε' T
  | ⟨e, n, h⟩ => ⟨e, n.trans k, fun a m => (h a (s m)).imp fun _ => le_trans (by gcongr)⟩

theorem rks_le {a} (m : a ∈ S) : Thin θ ε S → rks θ a ≤ ε
  | ⟨e, n, h⟩ => by
    obtain ⟨b, h⟩ := h a m
    have := rks_add_le θ (a - e * b) (e * b)
    rw [sub_add_cancel] at this
    linarith [rks_le_rank θ (e * b), rank_mul_le_left e b]

theorem union : Thin θ ε S → Thin θ ε' T → Thin θ (ε + ε') (S ∪ T)
  | ⟨e, n, h⟩, ⟨e', n', h'⟩ => by
    obtain ⟨y, a, b, l⟩ := exists_gcd e e'
    exact ⟨y, by linarith, fun x m => m.elim (fun m => (h x m).elim fun c k => ⟨e * c, by rwa [← mul_assoc, a]⟩) fun m => (h' x m).elim fun c k => ⟨e' * c, by rwa [← mul_assoc, b]⟩⟩

theorem mul {k : ℕ} (c : S.encard ≤ k) : Thin θ ε S → Thin θ' ε' T → Thin (θ + θ') (ε + k * ε') (S * T)
  | ⟨e, n, h⟩, ⟨e', n', h'⟩ => by
    lift S to Finset E using finite_of_encard_le_coe c
    replace c : (S.card : ℝ) ≤ k := by simpa using c
    obtain ⟨w, d, l⟩ := exists_dvd_all S (· * e')
    obtain ⟨y, ye, yw, ny⟩ := exists_gcd e w
    replace l := l.trans (Finset.sum_le_card_nsmul _ _ _ fun a _ => rank_mul_le_right a e')
    rw [nsmul_eq_mul] at l
    refine ⟨y, by linarith [mul_le_mul c n' (norm_nonneg _) k.cast_nonneg], ?_⟩
    rintro _ ⟨a, m, b, m', rfl⟩
    obtain ⟨x, p⟩ := h a m; obtain ⟨x', p'⟩ := h' b m'; obtain ⟨u, d⟩ := d a m
    refine ⟨e * (x * (b - e' * x')) + w * (u * x'), le_of_eq_of_le (congrArg _ ?_) ((rks_mul_le ..).trans (add_nonpos p p'))⟩
    rw [mul_add, ← mul_assoc y, ← mul_assoc y, ye, yw, ← mul_assoc w, ← d]; noncomm_ring

end Thin

variable {A A' B B' C : I → Set F} {s t : I → F} {S S' : Set Site}

def only (s : I → F) : I → Set F := fun q => {s q}

theorem only_mul (s t : I → F) : only (s * t) = only s * only t := funext fun _ => singleton_mul_singleton.symm
theorem only_one : only (1 : I → F) = 1 := rfl
theorem mul_union (A B C : I → Set F) : A * (B ⊔ C) = A * B ⊔ A * C := funext fun _ => Set.mul_union

def HasBoundedCard (A : I → Set F) : Prop := ∃ k : ℕ, ∀ q, (A q).encard ≤ k

omit [OpField F] in
theorem few_only_family (s : I → F) : HasBoundedCard (only s) := ⟨1, by simp [only]⟩
omit [OpField F] in
theorem hasBoundedCard_const {A : Set F} (f : A.Finite) : HasBoundedCard fun _ : I => A := ⟨_, fun _ => f.cast_ncard_eq.ge⟩
omit [OpField F] in
theorem HasBoundedCard.finite (h : HasBoundedCard A) (q) : (A q).Finite := finite_of_encard_le_coe (h.choose_spec q)
omit [OpField F] in
theorem HasBoundedCard.union : HasBoundedCard A → HasBoundedCard B → HasBoundedCard (A ⊔ B)
  | ⟨k, a⟩, ⟨l, b⟩ => ⟨k + l, fun q => (encard_union_le ..).trans (add_le_add (a q) (b q))⟩
theorem HasBoundedCard.mul : HasBoundedCard A → HasBoundedCard B → HasBoundedCard (A * B)
  | ⟨k, a⟩, ⟨l, b⟩ => ⟨k * l, fun q => by
    rw [Pi.mul_apply, ← image_mul_prod, Nat.cast_mul]; exact (encard_image_le ..).trans (encard_prod.trans_le (mul_le_mul' (a q) (b q)))⟩

def Stays (S : Set Site) (A : I → Set F) : Prop := ∀ q, ∀ a ∈ A q, Lies S a

theorem stays_only (h : Lies S s) : Stays S (only s) := by rintro q _ rfl; exact h.apply q
theorem Stays.mono (h : Stays S A) (l : S ⊆ S') : Stays S' A := fun q a m => (h q a m).mono l
theorem Stays.union (h : Stays S A) (k : Stays S B) : Stays S (A ⊔ B) := fun q a m => m.elim (h q a) (k q a)
theorem Stays.mul (h : Stays S A) (k : Stays S B) : Stays S (A * B) := by rintro q _ ⟨a, m, b, n, rfl⟩; exact lies_mul (h q a m) (k q b n)

theorem mul_comm_of_lies {A B : Set F} (h : ∀ a ∈ A, Lies S a) (k : ∀ b ∈ B, Lies Sᶜ b) : A * B = B * A :=
  (image2_congr fun a m b n => (Apart.commute ⟨S, h a m, k b n⟩).eq).trans (image2_swap ..)

theorem Stays.comm (h : Stays S A) (k : Stays Sᶜ B) : A * B = B * A := funext fun q => mul_comm_of_lies (h q) (k q)

theorem exists_stays [Countable I] (f : ∀ q, (A q).Finite) (c : S.Countable) : ∃ T ⊇ S, T.Countable ∧ Stays T A :=
  let ⟨T, t, h⟩ := exists_lies_all (countable_iUnion fun q => (f q).countable)
  ⟨S ∪ T, subset_union_left, c.union t, fun q a m => (h a (mem_iUnion_of_mem q m)).mono subset_union_right⟩

variable (K) in
def Inside (l : Filter I) (κ : I → ℝ) (A B : I → Set F) : Prop := ∀ Λ > 0, ∀ ε > 0, ∀ᶠ q in l, excess K (κ q * Λ) (A q) (B q) ≤ ε

namespace Inside
variable {l : Filter I} {κ : I → ℝ}

theorem of_span (h : ∀ q, A q ⊆ span Kᵐᵒᵖ (B q)) : Inside K l κ A B := fun _ _ _ p => .of_forall fun q => (excess_eq_zero (h q)).trans_le p.le
theorem of_le (h : A ≤ B) : Inside K l κ A B := of_span fun q => (h q).trans subset_span

theorem trans (h : Inside K l κ A B) (k : Inside K l κ B C) : Inside K l κ A C := fun Λ z ε p => by
  filter_upwards [h Λ z _ (half_pos p), k Λ z _ (half_pos p)] with q a b using (excess_triangle _ (B q) _).trans (by linarith)

theorem union (h : Inside K l κ A C) (k : Inside K l κ B C) : Inside K l κ (A ⊔ B) C := fun Λ z ε p => by
  filter_upwards [h Λ z _ (half_pos p), k Λ z _ (half_pos p)] with q a b using (excess_union (A q) (B q) _).trans (by linarith)

theorem iUnion [Fintype ι] {A : ι → I → Set F} (h : ∀ j, Inside K l κ (A j) C) : Inside K l κ (fun q => ⋃ j, A j q) C := fun Λ z ε p => by
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p (Fintype.card ι)
  filter_upwards [eventually_all.2 fun j => h j Λ z δ d] with q a
  exact (excess_iUnion ..).trans ((Finset.sum_le_sum fun j _ => a j).trans (by simpa using lt.le))

theorem mul (h : Inside K l κ A B) (f : HasBoundedCard C) : Inside K l κ (C * A) (C * B) := fun Λ z ε p => by
  obtain ⟨k, c⟩ := f
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p k
  filter_upwards [h Λ z δ d] with q a
  obtain ⟨s, e⟩ := (finite_of_encard_le_coe (c q)).exists_finset_coe
  replace c : (s.card : ℝ) ≤ k := by simpa [← e] using c q
  rw [Pi.mul_apply, Pi.mul_apply, ← e, ← iUnion_mul_left_image]
  refine (excess_biUnion s _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun x m => le_trans ?_ ((excess_lmul x _ _).trans a)).trans ?_)
  · exact excess_mono le_rfl subset_rfl (image_subset_image2_right m)
  · grw [nsmul_eq_mul, c, lt]

variable (K l κ) in
def group (A B : I → Set F) : AddSubgroup (I → F) where
  carrier := {s | Inside K l κ (only s * A) B}
  zero_mem' := of_span (by rintro q _ ⟨_, rfl, a, -, rfl⟩; simp)
  add_mem' {s t} h k := .trans (of_span (by
    rintro q _ ⟨_, rfl, a, m, rfl⟩
    exact mem_of_eq_of_mem (add_mul (s q) (t q) a) (add_mem (subset_span (.inl (mul_mem_mul rfl m))) (subset_span (.inr (mul_mem_mul rfl m)))))) (Inside.union h k)
  neg_mem' {s} h := .trans (of_span (by
    rintro q _ ⟨_, rfl, a, m, rfl⟩
    exact mem_of_eq_of_mem (neg_mul (s q) a) (Submodule.neg_mem _ (subset_span (mul_mem_mul rfl m))))) h

end Inside

variable (F I) in
structure Places where
  P : Type
  likely : Filter P
  term : P → I
  E : P → Type
  [field : ∀ p, VField (E p)]
  z (p) : F →ₒ E p

attribute [instance] Places.field

namespace Places
variable (𝓩 : Places F I)

def Faint (θ ε : ℝ) (A : I → Set F) : Prop := ∀ δ > 0, ∀ᶠ p in 𝓩.likely, Thin (θ - δ) (ε + δ) (𝓩.z p '' A (𝓩.term p))

def Low (θ ε : ℝ) (s : I → F) : Prop := ∀ δ > 0, ∀ᶠ p in 𝓩.likely, rks (θ - δ) (𝓩.z p (s (𝓩.term p))) ≤ ε + δ

variable {𝓩}

namespace Faint

theorem mono (h : 𝓩.Faint θ ε A) (l : θ' ≤ θ) (k : ε ≤ ε') (s : B ≤ A) : 𝓩.Faint θ' ε' B := fun δ d =>
  (h δ d).mono fun _ => Thin.mono (by linarith) (by linarith) (image_mono (s _))

theorem weaken (h : 𝓩.Faint θ ε A) (l : θ' ≤ θ) (k : ε ≤ ε') : 𝓩.Faint θ' ε' A := h.mono l k le_rfl

theorem low (h : 𝓩.Faint θ ε A) (m : ∀ q, s q ∈ A q) : 𝓩.Low θ ε s := fun δ d => (h δ d).mono fun _ => Thin.rks_le (mem_image_of_mem _ (m _))

theorem union (h : 𝓩.Faint θ ε A) (k : 𝓩.Faint θ ε' B) : 𝓩.Faint θ (ε + ε') (A ⊔ B) := fun δ d => by
  filter_upwards [h _ (half_pos d), k _ (half_pos d)] with p a b using (a.union b).mono (by linarith) (by linarith) (image_union ..).le

theorem mul_card {n : ℕ} (h : 𝓩.Faint θ ε A) (k : 𝓩.Faint θ' ε' B) (c : ∀ q, (A q).encard ≤ n) : 𝓩.Faint (θ + θ') (ε + n * ε') (A * B) := fun δ d => by
  obtain ⟨γ, z, lt⟩ := exists_pos_mul_lt d (n + 2)
  filter_upwards [h γ z, k γ z] with p a b
  exact (a.mul ((encard_image_le ..).trans (c _)) b).mono (by linarith [mul_nonneg n.cast_nonneg z.le]) (by linarith) (image_mul _).le

theorem mul (h : 𝓩.Faint θ ε A) (k : 𝓩.Faint θ' 0 B) (f : HasBoundedCard A) : 𝓩.Faint (θ + θ') ε (A * B) := by simpa using h.mul_card k f.choose_spec

end Faint

namespace Low

theorem faint (h : 𝓩.Low θ ε s) : 𝓩.Faint θ ε (only s) := fun δ d => 
  (h _ (half_pos d)).mono fun _ l => (thin_single (θ := θ - δ / 2) (by linarith) _).mono le_rfl (l.trans (by linarith)) image_singleton.le
theorem mono (h : 𝓩.Low θ ε s) (l : θ' ≤ θ) (k : ε ≤ ε') : 𝓩.Low θ' ε' s := (h.faint.mono l k le_rfl).low fun _ => rfl

theorem mul_faint (h : 𝓩.Low θ ε s) (k : 𝓩.Faint θ' ε' A) : 𝓩.Faint (θ + θ') (ε + ε') (only s * A) := by
  simpa using h.faint.mul_card k (n := 1) (by simp [only])

theorem mul (h : 𝓩.Low θ ε s) (k : 𝓩.Low θ' ε' t) : 𝓩.Low (θ + θ') (ε + ε') (s * t) := (h.mul_faint k.faint).low fun _ => mul_mem_mul rfl rfl

theorem add (h : 𝓩.Low θ ε s) (k : 𝓩.Low θ ε' t) : 𝓩.Low θ (ε + ε') (s + t) := fun δ d => by
  filter_upwards [h _ (half_pos d), k _ (half_pos d)] with p a b
  grw [Pi.add_apply, map_add, show θ - δ ≤ θ - δ / 2 by linarith, rks_add_le]; linarith

theorem copy (h : 𝓩.Low θ ε s) (g : 𝔖) : 𝓩.Low θ ε (g • s) := by simpa [Low] using h

theorem of_norm (h : ∀ᶠ p in 𝓩.likely, ‖s (𝓩.term p)‖ ≤ ε) : 𝓩.Low θ ε s := fun δ d =>
  h.mono fun p l => (rks_le_rank ..).trans (by rw [OpHom.rank_map]; linarith)

theorem tensor {h r x y : ℝ} (ap : s ⫫ t) (pole : 𝓩.Low (-h) 0 s) (a : 𝓩.Low θ ε s) (b : 𝓩.Low (r + h) x t) (c : 𝓩.Low (r - θ) y t) :
    𝓩.Low r (ε * x + y) (s * t) := fun δ d => by
  obtain ⟨γ, z, small, lt⟩ := ((eventually_lt_nhds (half_pos d)).and (ContinuousAt.eventually_lt (x₀ := 0) (f := fun γ => γ + (ε + γ) * (x + γ) + γ)
    (g := fun _ => ε * x + δ) (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  filter_upwards [pole γ z, a γ z, b γ z, c γ z] with p pole a b c
  replace ap : 𝓩.z p (s (𝓩.term p)) ⫫ 𝓩.z p (t (𝓩.term p)) := let ⟨S, u, v⟩ := ap; ⟨S, by simpa using u.apply _, by simpa using v.apply _⟩
  grw [Pi.mul_apply, map_mul, show r - δ ≤ r - 2 * γ by linarith]
  generalize 𝓩.z p (s (𝓩.term p)) = u at *
  generalize 𝓩.z p (t (𝓩.term p)) = w at *
  obtain ⟨k, split, off⟩ := exists_splits_apart (θ - γ) ap
  have one := rks_mul_le (r + h - γ) (-h - γ) (u * k * w) u
  have two : rks (r - 2 * γ) (_ * w) ≤ _ := rks_mul_le_of_left split.rest ..
  rw [rks_idem_mul (ap.mul off) split.idem_left split.left, split.rank_left, show r + h - γ + (-h - γ) = r - 2 * γ by ring] at one
  rw [show r - 2 * γ - (θ - γ) = r - θ - γ by ring] at two
  grw [show u * w = u * k * w * u + (u - u * k * u) * w by rw [mul_assoc _ w, ← ap.commute.eq]; noncomm_ring, rks_add_le]
  linarith [mul_le_mul a b (rks_nonneg ..) ((rks_nonneg ..).trans a)]

end Low

theorem faint_range [Fintype ι] {s : ι → I → F} (h : ∀ j, 𝓩.Low θ ε (s j)) : 𝓩.Faint θ (Fintype.card ι * ε) fun q => range (s · q) := by
  suffices ∀ J : Finset ι, 𝓩.Faint θ (J.card * ε) fun q => (s · q) '' J by simpa using this .univ
  refine Finset.cons_induction (fun δ d => .of_forall fun _ => ⟨0, by simpa using d.le, by simp⟩) fun j J _ k => ?_
  exact ((h j).faint.union k).mono le_rfl (by rw [Finset.card_cons]; push_cast; linarith) fun q => by rw [Finset.coe_cons]; exact image_insert_eq.le

end Places
end FormsAsCovers.Blur.Dense
