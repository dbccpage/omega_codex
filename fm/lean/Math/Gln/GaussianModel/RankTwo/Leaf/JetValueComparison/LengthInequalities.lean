import Gln.GaussianModel.RankTwo.Leaf.Jensen.Basic
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ α β : Type} [Finite ι] [Finite κ] {L M : K.Mod ι} {s t c δ : ℝ} {S : Set Site}

def Lowers (f : K.Map ι κ) (t : ℝ) : Prop := (sub.onMap f).image (ball 0) ≤ ball t

theorem image_sub (f : K.Map ι κ) (X : K.Sub ι) : (sub.onMap f).image (sub X) = sub (f.image X) := by simp [Lin.Map.image]

theorem Lowers.le {f : K.Map ι κ} (h : Lowers f t) (s) : (sub.onMap f).image (ball s) ≤ ball (s + t) := by
  have := (twist s).mono h
  rw [Lin.Map.image, ← Hom.map_graph] at this ⊢
  rwa [Hom.map_relImage, twist_sub, twist_ball, twist_ball, add_zero] at this

theorem Lowers.image_lat {f : K.Map ι κ} (h : Lowers f 0) (X) : (sub.onMap f).image (lat X) ≤ lat (f.image X) :=
  le_inf (by rw [← image_sub]; gcongr; simp) (le_trans (by gcongr; simp) h)

theorem Lowers.comp {f : K.Map ι κ} {g : K.Map κ α} [Finite α] (h : Lowers f s) (k : Lowers g t) : Lowers (g.comp f) (s + t) := by
  rw [Lowers, Hom.onMap_comp, Lin.Map.image_comp]; exact (Lin.Map.image_mono _ h).trans (k.le s)

theorem le_image_sup {f : K.Map ι ι} {Z : K.Sub ι} (h : ∀ x, x - f x ∈ Z) (L : K.Mod ι) : L ≤ (sub.onMap f).image L ⊔ sub Z := fun x m => by
  have : (sub.onMap (1 - f)).image (sub ⊤) ≤ sub Z := by
    rw [image_sub, sub_le_sub_iff_le, Lin.Map.image_le_iff]; exact fun x _ => by simpa using h x
  exact Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, _, this (Lin.Map.mem_image.2 ⟨x, by simp, rfl⟩), by simp⟩

theorem len_compare {f : K.Map ι κ} {g : K.Map κ ι} {X Z : K.Sub ι} {X' Z' : K.Sub κ} (hf : Lowers f 0) (hg : Lowers g 0) (x : f.image X ≤ X')
    (z : g.image Z' ≤ Z) (e : ∀ x, x - g (f x) ∈ Z) : len (lat X) (ball s ⊔ sub Z) ≤ len (lat X') (ball s ⊔ sub Z') := by
  have a := le_image_sup (f := g.comp f) e (lat X)
  rw [Hom.onMap_comp, Lin.Map.image_comp] at a
  grw [hf.image_lat, x] at a
  have b : (sub.onMap g).image (ball s ⊔ sub Z') ≤ ball s ⊔ sub Z := by grw [Lin.Map.image_sup, image_sub, hg.le, z, add_zero]
  have w := hg.image_lat X'
  refine (len_mono_left a _).trans ?_
  rw [len_sup_of_le le_sup_right]
  exact (len_mono_right _ b (Within.relImage .rfl (by within))).trans (len_relImage_le ..)

theorem mul_len_iterate {P : K.Mod ι → K.Mod ι} {N} {k : ℕ} (m : Monotone P) (l : P L ≤ L) (i : ∀ A B, P A ≲ P B → len A B ≤ len (P A) (P B)) (n : L ≤ N)
    (w : L ≲ P^[k] L) (h : ∀ j ≤ k, P^[j] L ≤ P L → P^[j] N ⊓ L ≤ M) : k * len L M ≤ len L (P^[k] N) := by
  induction k with
  | zero => simp [len_nonneg]
  | succ k ih =>
    have anti := m.antitone_iterate_of_map_le l
    have u := w.trans_le (m.iterate _ n)
    have b : (P L ⊔ P^[k + 1] N) ⊓ L ≤ M := by
      have : P N ⊓ L ≤ M := by simpa using h 1 (by omega)
      rw [sup_inf_assoc_of_le _ l]
      exact sup_le ((le_inf (m n) l).trans this) (h _ le_rfl (by simpa using anti (show 1 ≤ k + 1 by omega)))
    have c := len_mono_right L b ((u.trans_le le_sup_right).inf .rfl)
    rw [len_inf'] at c
    rw [Function.iterate_succ_apply'] at u c ⊢; push_cast
    linarith [len_eq_of_le_left l _ u, i _ _ (l.trans_within u), ih (w.trans_le (anti k.le_succ)) fun j l => h j (by omega)]

theorem mul_len_le {f : K.Map ι ι} (i : Function.Injective f) (l : Lowers f 0) {k : ℕ} (p : 0 ≤ c) (b : ball c ≤ (sub.onMap (f ^ k)).image (ball 0))
    {X Y Z : K.Sub ι} (x : f.image X ≤ X) (y : ∀ j ≤ k, (f ^ j).image Y ≤ Z) (m : (sub.onMap f).image (lat X) ≤ M) (v : ball 0 ≲ M) :
    k * len (lat X) M ≤ k * len (lat Z) M + c * exc X Y := by
  have pow (j : ℕ) : Function.Injective ⇑(f ^ j) ∧ (f ^ j).image X ≤ X ∧ ∀ L, (sub.onMap f).image^[j] L = (sub.onMap (f ^ j)).image L := by
    induction j with
    | zero => exact ⟨fun _ _ => by simp, by simp⟩
    | succ j h =>
      rw [show f ^ (j + 1) = f.comp (f ^ j) from pow_succ' ..]
      exact ⟨i.comp h.1, (Lin.Map.image_comp ..).trans_le ((f.image_mono h.2.1).trans x), by simp only [Function.iterate_succ_apply', h.2.2]; simp⟩
  have back {f : K.Map ι ι} (i : Function.Injective f) (L) : (sub.onMap f).preimage ((sub.onMap f).image L) = L := by
    have : f.ker = ⊥ := by ext; simp [map_eq_zero_iff _ i]
    rw [Lin.Map.preimage_image, sup_eq_left]
    exact le_trans (by simpa using congr(sub $this).le) bot_le
  have deep : twist c (lat X) ≤ (sub.onMap (f ^ k)).image (lat X) := by
    rw [twist_lat, lat, inf_comm, inf_comm (sub X)]
    conv_rhs => rw [← back (pow k).1 (sub X), Lin.Map.image_inf_preimage, image_sub, eq_of_le_of_rk_le (pow k).2.1 (Lin.Map.rk_image_eq _ X (pow k).1).ge]
    exact inf_le_inf_right _ b
  have low := (l.image_lat X).trans (lat_mono x)
  have := mul_len_iterate (P := (sub.onMap f).image) (L := lat X) (M := lat Z ⊔ M) (N := lat X ⊔ sub (X ⊓ Y)) (k := k) (fun _ _ => Lin.Map.image_mono _) low
    (fun A B w => by
      have := len_relPreimage_le (sub.onMap f).graph _ _ w
      rwa [← Lin.Map.preimage, ← Lin.Map.preimage, back i, back i] at this)
    le_sup_left ⟨c, (pow k).2.2 _ ▸ deep⟩ fun j h l => by
      rw [(pow _).2.2] at l ⊢
      grw [Lin.Map.image_sup, image_sub, l, inf_le_right (a := X), y _ h]
      refine (inf_le_inf_left _ (lat_le_ball X)).trans ?_
      rw [sup_inf_assoc_of_le _ (low.trans (lat_le_ball X)), sup_comm]; exact sup_le_sup_left m _
  rw [(pow k).2.2, Lin.Map.image_sup, image_sub] at this
  have h := len_sup_sub_le p deep X ((f ^ k).image (X ⊓ Y))
  rw [len_of_le (le_sup_of_le_right (lat_le_sub X)), excess_of_ge₂ ((Lin.Map.image_mono _ inf_le_left).trans (pow k).2.1), Lin.Map.rk_image_eq _ _ (pow k).1,
    ← excess_eq_rank_sub_rank_inf₂] at h
  grw [len_triangle (lat X) (lat Z ⊔ M) M (((lat_within_ball X 0).trans v).trans_le le_sup_right) (((lat_within_ball Z 0).trans v).sup .rfl), len_sup]
  linarith

theorem len_sup_pow (L M : K.Mod ι) (B : K.Sub Unit) (w : L ≲ M := by within) (h : Apart (sub B) L := by sites) (h' : Apart (sub B) M := by sites) :
    len L (M ⊔ (sub B).pow ι) = (1 - rk B) * len L M := by
  have := len_split ((sub B).pow ι) (le_sup_right : M ≤ L ⊔ M)
  rw [← len_inf_of_le (Z := M) inf_le_right, ← lat_smul, ← lat_smul, len_smul_right .., fibreRank_lat, len_sup, len_sup_of_le le_sup_left] at this
  linarith

theorem len_sup_pow_le {N : K.Mod ι} {A B : K.Sub Unit} (l : L ≤ N) (w : N ≲ M) (n : Lies S N) (m : Lies S M) (a : On Sᶜ A) (b : On Sᶜ B) :
    len L (M ⊔ (sub B).pow ι) ≤ len L (M ⊔ (sub A).pow ι) + exc A B * len N M := by
  have h : M ⊔ (sub B).pow ι ≤ M ⊔ (sub (A ⊔ B)).pow ι := by gcongr; simp
  have k : M ⊔ (sub A).pow ι ≤ M ⊔ (sub (A ⊔ B)).pow ι := by gcongr; simp
  have := len_eq_of_le_right N h
  rw [len_sup_pow .., len_sup_pow ..] at this
  grw [len_eq_of_le_right L h, len_mono_right L k, len_mono_left (inf_le_inf_right _ l) _, exc]; linarith

theorem len_pow_sup (I J : K.Mod Unit) (Z : K.Sub ι) (w : I ≲ J := by within) (h : Apart I (sub Z) := by sites) (h' : Apart J (sub Z) := by sites) :
    len (I.pow ι) (J.pow ι ⊔ sub Z) = (Nat.card ι - rk Z) * len I J := by
  have := len_split (sub Z) (le_sup_right : J.pow ι ≤ I.pow ι ⊔ J.pow ι)
  rw [len_sup, len_sup_of_le le_sup_left, ← len_inf_of_le (Z := J.pow ι) inf_le_right, ← pow_sup, inf_comm, inf_comm (J.pow ι), ← smul_lat, ← smul_lat,
    len_smul_left .., fibreRank_lat, len_sup, len_pow ..] at this
  linarith

theorem excMod_mul_le (L M : K.Mod ι) (Y B : K.Sub Unit) (p : 0 < t) (w : L ≲ M) (l : Lies S L) (m : Lies S M) (y : On Sᶜ Y) (b : On Sᶜ B) :
    excMod t Y B * len (twist t L) M ≤ len (lat Y • L) (M ⊔ (sub B).pow ι) := by
  obtain ⟨X, a, x, r⟩ := Apart.exists_lat_le (Y := twist (-t) (lat Y ⊔ sub B)) (Z := L.prod M) (by sites)
  obtain ⟨a, a'⟩ := apart_prod_right.1 a
  have e : excMod t Y B ≤ rk X - rk B := by
    have h : (lat (Y.prod B)).map (.fst + .snd) ≤ lat Y ⊔ sub B := by rw [lat_prod, ← Lin.Sub.sup_eq_map]; gcongr; simp
    have := (rkMod_mono le_rfl h p).trans (rkMod_le_rk_lead _)
    rw [lead, ← r, Spec.rk_eq, rkMod, inf_of_le_left (map_le_ball _ (lat_le_ball _))] at this
    rw [excMod_eq_test, test]; linarith
  have k : (twist t L ⊔ M) ⊓ (sub X).pow ι ⊔ M ≤ lat Y • L ⊔ (M ⊔ (sub B).pow ι) := by
    rw [← lat_smul, smul_sup_eq]
    grw [smul_le_self (Y := M) (lat_le_ball X), smul_le_left (Y := twist t L) x, twist_smul, smul_twist, twist_twist, neg_add_cancel, twist_zero, sup_smul_eq,
      smul_le_span_pow (sub B), span_sub]
    order
  have v : lat Y • L ≤ L := smul_le_self (lat_le_ball _)
  have h := len_triangle (twist t L ⊔ M) ((twist t L ⊔ M) ⊓ (sub X).pow ι ⊔ M) (M ⊔ (sub B).pow ι)
  grw [len_mono_left k _, len_sup, inf_sup_assoc_of_le _ le_sup_right, len_inf, sup_comm _ M, sup_comm _ M, len_sup_pow .., len_sup_pow _ _ X, len_sup'] at h
  nlinarith [len_nonneg (twist t L) M]

def meet (s : ℝ) (I : Finset α) (A : α → K.Sub ι) : K.Mod ι := I.inf fun j => ball s ⊔ sub (A j)

theorem ball_le_meet (s) (I : Finset α) (A : α → K.Sub ι) : ball s ≤ meet s I A := Finset.le_inf fun _ _ => le_sup_left

@[simp] theorem meet_empty (A : α → K.Sub ι) : meet s ∅ A = ⊤ := rfl

theorem meet_insert [DecidableEq α] (i I) (A : α → K.Sub ι) : meet s (insert i I) A = (ball s ⊔ sub (A i)) ⊓ meet s I A := inf_insert

theorem lies_meet (s) (I : Finset α) {A : α → K.Sub ι} (h : ∀ j, On S (A j)) : Lies S (meet s I A) := by unfold meet; sites

theorem le_meet (s) {I : Finset α} {A : α → K.Sub ι} {X} (h : ∀ j ∈ I, X ≤ A j) : ball s ⊔ sub X ≤ meet s I A := Finset.le_inf fun j m => by grw [h j m]

theorem len_ball_sup (A : K.Sub Unit) (p : 0 ≤ s) : len (ball 0) (ball s ⊔ sub A) = s * (1 - rk A) := by
  simpa [len_ball_ball p, mul_comm] using len_sup_pow (ball 0 : K.Mod Unit) (ball s) A

variable (I : Finset α) {X Z : K.Sub ι} {A T : α → K.Sub Unit}

theorem len_le_meet (X : K.Sub ι) (p : 0 ≤ s) (z : On S Z) (a : ∀ j, On Sᶜ (A j)) : len (lat X) (ball s ⊔ sub (Z ⊔ (I.inf A).pow ι)) ≤
    len (lat X) (meet s I fun j => Z ⊔ (A j).pow ι) + (Nat.card ι - rk Z) * (s * (1 - rk (I.inf A)) - len (ball 0) (meet s I A)) := by
  classical
  have e (B : K.Sub Unit) : ball s ⊔ sub (Z ⊔ B.pow ι) = (ball s ⊔ sub B).pow ι ⊔ sub Z := by simp [pow_sup, sup_comm (sub Z), sup_assoc]
  have h (N : K.Mod Unit) (l : N ≤ ball 0) (n : Lies Sᶜ N) : (Nat.card ι - rk Z) * len N (meet s I A) ≤ len (N.pow ι) (meet s I fun j => Z ⊔ (A j).pow ι) := by
    induction I using Finset.induction generalizing N with
    | empty => simp
    | insert i I _ ih =>
      have := a i; have := ball_le_meet s I A; have := ball_le_meet s I fun j => Z ⊔ (A j).pow ι
      have : N.pow ι ≤ ball 0 := by grw [l]; simp
      rw [meet_insert, meet_insert, len_inf_eq .., len_inf_eq .., e, len_pow_sup .., mul_add]
      grw [ih _ (inf_le_of_left_le l) (by sites), pow_inf]
      exact add_le_add le_rfl (len_mono_left (inf_le_inf_left _ le_sup_left) _)
  have l := le_meet s (I := I) (X := Z ⊔ (I.inf A).pow ι) (A := fun j => Z ⊔ (A j).pow ι) fun j m => by grw [Finset.inf_le m]
  have k := len_pow_sup (ball 0) (ball s ⊔ sub (I.inf A)) Z
  specialize h (ball 0) le_rfl (by simp)
  rw [← e, len_ball_sup _ p] at k
  rw [ball_pow] at h k
  linarith [len_eq_of_le_right (lat X) l, len_eq_of_le_right (ball 0) l,
    len_mono_left (inf_le_inf_right (meet s I fun j => Z ⊔ (A j).pow ι) (lat_le_ball X)) (ball s ⊔ sub (Z ⊔ (I.inf A).pow ι))]

theorem sum_len_le {B : α → K.Sub ι} (p : 0 ≤ s) (x : On S X) (z : On S Z) (t : ∀ j, On Sᶜ (T j)) (b : ∀ j, Z ⊔ (T j).pow ι ≤ B j) :
    ∑ j ∈ I, len (lat X) (ball s ⊔ sub (B j)) ≤ len (lat X) (meet s I B) + exc ⊤ Z * (s * ∑ j ∈ I, (1 - rk (T j)) - len (ball 0) (meet s I T)) := by
  classical
  have h (j) (N : K.Mod Unit) (n : Lies Sᶜ N) (l : N ≤ ball s ⊔ sub (T j)) : N • (lat X ⊔ sub Z) ≤ ball s ⊔ sub (B j) := by
    have := t j
    grw [smul_le_left l, sup_smul_eq, smul_le_span_pow (sub _), ball_smul, Hom.map_sup, lat_le_ball, ← b]; simp [sup_assoc]
  induction I using Finset.induction with
  | empty => simp
  | insert i I n ih =>
    have := t i; have := ball_le_meet s I B; have := ball_le_meet s I T; have := lies_meet s I t
    have h₁ := h i (ball 0 ⊓ (ball s ⊔ sub (T i))) (by sites) inf_le_right
    have h₂ : (ball 0 ⊓ meet s I T) • (lat X ⊔ sub Z) ≤ meet s I B := Finset.le_inf fun j m => h j _ (by sites) (inf_le_of_right_le (Finset.inf_le m))
    have z₁ (j) : sub Z ≤ ball s ⊔ sub (B j) := le_sup_of_le_right (sub.mono (le_sup_left.trans (b j)))
    have z₂ : sub Z ≤ meet s I B := Finset.le_inf fun j _ => z₁ j
    have e := len_smul_left (ball 0) (ball 0 ⊓ (ball s ⊔ sub (T i)) ⊔ ball 0 ⊓ meet s I T) (lat X ⊔ sub Z)
    have w : (ball 0 : K.Mod Unit) • (lat X ⊔ sub Z) ≲ (ball 0 ⊓ (ball s ⊔ sub (T i)) ⊔ ball 0 ⊓ meet s I T) • (lat X ⊔ sub Z) := .smul (by within) .rfl
    rw [ball_smul, twist_zero, sup_smul_eq] at e w
    have k := len_mono_right _ (sup_le_sup (le_inf (smul_le_self inf_le_left) h₁) (le_inf (smul_le_self inf_le_left) h₂)) w
    have m {ι : Type} [Finite ι] (L M N : K.Mod ι) (w : L ≲ M) (w' : L ≲ N) : len L (L ⊓ M ⊔ L ⊓ N) = len L M + len L N - len L (M ⊓ N) := by
      have := len_modular_right (inf_le_left : L ⊓ M ≤ L) (L ⊓ N) (by simp [w, w'])
      simp only [← inf_inf_distrib_left, len_inf] at this; linarith
    replace k := (k.trans e.le).trans (mul_le_mul_of_nonneg_left (c := exc ⊤ Z) (by rw [lat_sup_sub]; gcongr; simp) (len_nonneg ..))
    clear w e h₁ h₂
    rw [m _ _ _ (by within) (by within), m _ _ _ (by within) (by within), len_sup_of_le (z₁ i), len_sup_of_le z₂, len_sup_of_le (le_inf (z₁ i) z₂),
      len_ball_sup _ p] at k
    rw [sum_insert n, sum_insert n, meet_insert, meet_insert]; linarith

theorem chain_le [Fintype β] {Y : β → K.Sub Unit} {B : β → α → K.Sub Unit} {C : α → K.Sub ι} (p : 0 < t) (d : 0 ≤ δ) (c : ∀ j, On S (C j))
    (y : ∀ k, On Sᶜ (Y k)) (b : ∀ k j, On Sᶜ (B k j)) (far : ∀ j ∈ I, δ ≤ ∑ k, excMod t (Y k) (B k j)) (z : ∀ j, Z ≤ C j) (m : Lies S L) (l : L ≤ ball 0) :
    δ * (len L (meet s I C) - #I * (t * exc ⊤ Z)) ≤ ∑ k, len (lat (Y k) • L) (meet s I fun j => C j ⊔ (B k j).pow ι) := by
  classical
  induction I using Finset.induction generalizing L with
  | empty => simp
  | insert i I n ih =>
    have := c i; have := ball_le_meet s I C
    have h₁ := ih (L := L ⊓ (ball s ⊔ sub (C i))) (fun j h => far j (mem_insert_of_mem h)) (by sites) (inf_le_of_left_le l)
    have h₂ (k) : excMod t (Y k) (B k i) * len (twist t L) (ball s ⊔ sub (C i)) +
        len (lat (Y k) • (L ⊓ (ball s ⊔ sub (C i)))) (meet s I fun j => C j ⊔ (B k j).pow ι) ≤
        len (lat (Y k) • L) (meet s (insert i I) fun j => C j ⊔ (B k j).pow ι) := by
      have := y k; have := ball_le_meet s I fun j => C j ⊔ (B k j).pow ι
      have v : lat (Y k) • L ≤ L := smul_le_self (lat_le_ball _)
      rw [meet_insert, len_inf_eq .., Hom.map_sup, Lax.map_pow, ← sup_assoc, smul_inf_eq]
      exact add_le_add (excMod_mul_le L _ _ _ p (by within) m (by sites) (y k) (b k i))
        (len_mono_left (inf_le_inf_left _ (le_sup_of_le_left (smul_le_self (lat_le_ball _)))) _)
    have h₃ := sum_le_sum (s := univ) fun k _ => h₂ k
    rw [sum_add_distrib, ← sum_mul] at h₃
    have z : sub Z ≤ ball s ⊔ sub (C i) := le_sup_of_le_right (sub.mono (z i))
    have h₄ := len_triangle (L ⊔ sub Z) (twist t (L ⊔ sub Z)) (ball s ⊔ sub (C i))
    rw [len_twist_eq_fibreRank _ p.le, fibreRank_sup_sub .., Hom.map_sup, twist_sub, len_sup_of_le z, len_sup_of_le z] at h₄
    have h₅ : t * exc (span L) Z ≤ t * exc ⊤ Z := by gcongr; simp
    rw [meet_insert, len_inf_eq .., card_insert_of_notMem n]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (far i (by simp)) (len_nonneg (twist t L) (ball s ⊔ sub (C i)))]

theorem tendsto_saturate (l : L ≤ ball 0) : Tendsto (fun s => len (lat (span L)) (L ⊔ ball s) / s) atTop (𝓝 0) := by
  refine (sub_self (rk (span L)) ▸ (tendsto_rkMod_atTop L).const_sub (rk (span L))).congr' ((eventually_gt_atTop 0).mono fun s p => ?_)
  have := len_eq_of_le_left (le_lat_span l) (ball s)
  rw [len_lat_ball _ p.le] at this
  simp only [rkMod, inf_of_le_left l]; field_simp; linarith

end RankTwoForms.Leaf.JetValueComparison
