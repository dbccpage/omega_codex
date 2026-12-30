import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function

variable {α β γ ι : Type*} [MulAction 𝔖 α] [MulAction 𝔖 β] [MulAction 𝔖 γ] {x : α} {y : β} {z : γ} {g h : 𝔖} {S T : Set Site}
  {A B R : Type} [Ring A] [Ring B] [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] [NRing R]

theorem lies_smul_iff : Lies S (g • x) ↔ Lies (g ⁻¹' S) x :=
  ⟨fun l => by simpa [Equiv.image_symm_eq_preimage] using l.image g⁻¹, fun l => by simpa using l.image g⟩

theorem _root_.GaussianFoundations.Laurent.Apart.exists_glue (a : x ⫫ y) (b : g • x ⫫ h • y) : ∃ k : 𝔖, k • x = g • x ∧ k • y = h • y := by
  obtain ⟨⟨S, l, l'⟩, T, m, m'⟩ := a, b
  obtain ⟨U, u, c, l⟩ := (l.inter (lies_smul_iff.1 m)).exists_countable
  obtain ⟨V, w, d, l'⟩ := (l'.inter (lies_smul_iff.1 m')).exists_countable
  obtain ⟨k, e, f⟩ := GaussianFoundations.Site.exists_glue₂ c d g h (by grind) (by grind)
  exact ⟨k, l.congr e, l'.congr f⟩

section
variable {α : ι → Type*} [∀ i, MulAction 𝔖 (α i)] {x : ∀ i, α i}

def Separate (x : ∀ i, α i) : Prop := ∃ S : ι → Set Site, Pairwise (Disjoint on S) ∧ ∀ i, Lies (S i) (x i)

theorem Separate.pairwise : Separate x → Pairwise fun i j => x i ⫫ x j := fun ⟨_, d, l⟩ i j n => (l i).apart (l j) (d n)

theorem Separate.of {β : ι → Type*} [∀ i, MulAction 𝔖 (β i)] {y : ∀ i, β i} (s : Separate x)
    (e : ∀ i (g : 𝔖), g • x i = x i → g • y i = y i) : Separate y := s.imp fun _ h => ⟨h.1, fun i => (h.2 i).of (e i)⟩

theorem separate_iff [Finite ι] [∀ i, Nominal (α i)] : Separate x ↔ Pairwise fun i j => x i ⫫ x j := by
  refine ⟨Separate.pairwise, fun p => ?_⟩
  classical
  have := Fintype.ofFinite ι
  choose! S l m using fun i j (n : i ≠ j) => p n
  refine ⟨fun i => (Finset.univ.erase i).inf fun j => S i j ∩ (S j i)ᶜ, fun i j n => ?_, fun i => ?_⟩
  · exact Disjoint.mono (Finset.inf_le (b := j) (by simp [n.symm])) (Finset.inf_le (b := i) (by simp [n])) (by grind)
  · exact Finset.inf_induction (p := (Lies · (x i))) (Nominal.lies _) (fun _ h _ k => h.inter k) fun j n =>
      (l i j (Finset.ne_of_mem_erase n).symm).inter (m j i (Finset.ne_of_mem_erase n))

theorem Separate.exists_glue [Countable ι] {g : ι → 𝔖} (a : Separate x) (b : Separate fun i => g i • x i) :
    ∃ k : 𝔖, ∀ i, k • x i = g i • x i := by
  obtain ⟨⟨S, s, l⟩, T, t, m⟩ := a, b
  choose U u c l using fun i => ((l i).inter (lies_smul_iff.1 (m i))).exists_countable
  obtain ⟨k, e⟩ := GaussianFoundations.Site.exists_glue c g (fun i j n => (s n).mono (fun _ h => (u i h).1) fun _ h => (u j h).1)
    fun i j n => (t n).mono (image_subset_iff.2 fun _ h => (u i h).2) (image_subset_iff.2 fun _ h => (u j h).2)
  exact ⟨k, fun i => (l i).congr (e i)⟩

end

section
variable [Nominal α] [Nominal β] [Nominal γ] (j : Site ↪ Site)

theorem exists_move (x : α) : ∃ h : 𝔖, ∀ S (g : 𝔖), Lies S x → (∀ s ∈ S, g s = j s) → h • x = g • x := by
  obtain ⟨T, c, l⟩ := exists_lies x
  obtain ⟨h, e⟩ := GaussianFoundations.Site.exists_extend c j.injective.injOn
  exact ⟨h, fun S g m f => (l.inter m).congr fun s k => (e s k.1).trans (f s k.2).symm⟩

def move (x : α) : α := (exists_move j x).choose • x

theorem exists_move_eq (x : α) : ∃ g : 𝔖, move j x = g • x := ⟨_, rfl⟩
theorem move_eq (l : Lies S x) (e : ∀ s ∈ S, g s = j s) : move j x = g • x := (exists_move j x).choose_spec S g l e
theorem move_eq_self (l : Lies S x) (e : ∀ s ∈ S, j s = s) : move j x = x := (move_eq (g := 1) j l (by simp +contextual [e])).trans (one_smul ..)

theorem map_move (f : α → β) (e : ∀ (g : 𝔖) x, f (g • x) = g • f x) (x : α) : f (move j x) = move j (f x) := by
  obtain ⟨T, c, l⟩ := exists_lies x
  obtain ⟨h, k⟩ := GaussianFoundations.Site.exists_extend c j.injective.injOn
  rw [move_eq j l k, e, move_eq j (l.of fun g i => by rw [← e, i]) k]

@[simp] theorem move_pair : move j (x, y) = (move j x, move j y) := Prod.ext (map_move j Prod.fst (by simp) _) (map_move j Prod.snd (by simp) _)

theorem map_move₂ (f : α → β → γ) (e : ∀ (g : 𝔖) x y, f (g • x) (g • y) = g • f x y) (x y) : f (move j x) (move j y) = move j (f x y) := by
  simpa using map_move j (fun p : α × β => f p.1 p.2) (fun g p => e g _ _) (x, y)

theorem lies_move (l : Lies S x) : Lies (j '' S) (move j x) := by
  obtain ⟨T, t, c, l⟩ := l.exists_countable
  obtain ⟨h, k⟩ := GaussianFoundations.Site.exists_extend c j.injective.injOn
  rw [move_eq j l k]; exact (l.image h).mono (by grind)

theorem move_smul (e : ∀ s, j (g s) = h (j s)) (x : α) : move j (g • x) = h • move j x := by
  obtain ⟨T, c, l⟩ := exists_lies x
  obtain ⟨p, k⟩ := GaussianFoundations.Site.exists_extend c j.injective.injOn
  rw [move_eq j l k, move_eq (g := h * p * g⁻¹) j (l.image g) (forall_mem_image.2 fun s m => by simp [e, k s m])]; simp [mul_smul]

theorem move_injective : Injective (move j : α → α) := fun x y e => by
  obtain ⟨g, k⟩ := exists_move_eq j (x, y)
  simp only [move_pair, Prod.smul_mk, Prod.mk.injEq] at k; simpa [k] using e

def moveHom [Nominal A] : A →+* A where
  toFun := move j
  map_one' := smul_one _
  map_zero' := smul_zero _
  map_mul' a b := (map_move₂ j (· * ·) (by simp) a b).symm
  map_add' a b := (map_move₂ j (· + ·) (by simp) a b).symm

@[simp] theorem moveHom_apply [Nominal A] (a : A) : moveHom j a = move j a := rfl

theorem exists_sites_embedding (c : T.Countable) : ∃ j : ℕ × Site ↪ Site, ∀ p, j p ∉ T := by
  have lt : Cardinal.mk T < .mk Site := c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk
  obtain ⟨j⟩ : Nonempty (ℕ × Site ↪ (Tᶜ : Set Site)) := (Cardinal.le_def ..).1 (by simp [Cardinal.mk_compl_of_infinite T lt])
  exact ⟨j.trans (.subtype _), fun p => (j p).2⟩

def copySites (f : Frame) (n : ℕ) : Site ↪ Site := (Embedding.sectR n Site).trans (exists_sites_embedding (countable_range f)).choose

def fresh (f : Frame) (n : ℕ) (x : α) : α := move (copySites f n) x

variable (f : Frame) {m n : ℕ}

theorem exists_fresh_eq (n) (x : α) : ∃ g : 𝔖, fresh f n x = g • x := ⟨_, rfl⟩
theorem lies_fresh (n) (x : α) : Lies (range (copySites f n)) (fresh f n x) := image_univ ▸ lies_move _ (Nominal.lies x)
theorem disjoint_copySites (h : m ≠ n) : Disjoint (range (copySites f m)) (range (copySites f n)) := by simp [disjoint_range_iff, copySites, h]
theorem fresh_apart_fresh (h : m ≠ n) (x : α) (y : β) : fresh f m x ⫫ fresh f n y := (lies_fresh f m x).apart (lies_fresh f n y) (disjoint_copySites f h)

@[simp] theorem fresh_apart (n) (x : α) : fresh f n x ⫫ f :=
  apart_frame_iff.2 ((lies_fresh f n x).mono (range_subset_iff.2 fun _ => (exists_sites_embedding (countable_range f)).choose_spec _))

@[simp] theorem fresh_pair : fresh f n (x, y) = (fresh f n x, fresh f n y) := move_pair _
@[simp] theorem fresh_inj {x y : α} : fresh f n x = fresh f n y ↔ x = y := (move_injective _).eq_iff

@[simp] theorem map_fresh {F : Type*} [FunLike F α β] [MulActionHomClass F 𝔖 α β] (φ : F) : φ (fresh f n x) = fresh f n (φ x) :=
  map_move _ φ (map_smul φ) x

variable [Nominal A] {a b : A}

def freshHom (n : ℕ) : A →+* A := moveHom (copySites f n)

@[simp] theorem freshHom_apply : freshHom f n a = fresh f n a := rfl
@[simp] theorem fresh_one : fresh f n (1 : A) = 1 := map_one (freshHom f n)
@[simp] theorem fresh_zero : fresh f n (0 : A) = 0 := map_zero (freshHom f n)
@[simp] theorem fresh_mul : fresh f n (a * b) = fresh f n a * fresh f n b := map_mul (freshHom f n) a b
@[simp] theorem fresh_add : fresh f n (a + b) = fresh f n a + fresh f n b := map_add (freshHom f n) a b
@[simp] theorem fresh_sub : fresh f n (a - b) = fresh f n a - fresh f n b := map_sub (freshHom f n) a b
@[simp] theorem fresh_neg : fresh f n (-a) = -fresh f n a := map_neg (freshHom f n) a
@[simp] theorem fresh_pow : fresh f n (a ^ m) = fresh f n a ^ m := map_pow (freshHom f n) a m
@[simp] theorem rank_fresh {E : Type} [OpField E] (a : E) : ‖fresh f n a‖ = ‖a‖ := rank_smul _ a

theorem exists_separate_copies [Countable ι] {α : ι → Type*} [∀ i, MulAction 𝔖 (α i)] [∀ i, Nominal (α i)] (x : ∀ i, α i) (z : γ) :
    ∃ g : ι → 𝔖, Separate (fun i => g i • x i) ∧ (fun i => g i • x i) ⫫ z := by
  obtain ⟨f, l⟩ := exists_frame z
  obtain ⟨n, i⟩ := Countable.exists_injective_nat ι
  choose g e using fun i => exists_fresh_eq f (n i) (x i)
  refine ⟨g, ⟨_, fun _ _ h => disjoint_copySites f (i.ne h), fun i => by simpa [e] using lies_fresh f (n i) (x i)⟩, l.of_frame (apart_frame_iff.2 ?_)⟩
  choose T t c k using fun i => apart_frame_iff.1 (e i ▸ fresh_apart f (n i) (x i))
  exact ⟨⋃ i, T i, iUnion_subset t, countable_iUnion c, fun p h => funext fun i => k i p fun s m => h s (mem_iUnion.2 ⟨i, m⟩)⟩

end

macro_rules | `(tactic| apart_close) => `(tactic| with_reducible first
  | exact fresh_apart _ _ _ | exact (fresh_apart _ _ _).symm | exact fresh_apart_fresh _ (by omega) _ _)

namespace IsPow
variable {a b c : A} {m n : ℕ}

@[simp] theorem zero_iff : IsPow a 0 b ↔ b = 1 := ⟨fun | .zero => rfl, fun e => e ▸ .zero⟩

theorem smul (p : IsPow a n b) (g : 𝔖) : IsPow a n (g • b) := by
  induction p with
  | zero => simp
  | succ h _ k i => simpa [mul_smul] using i.succ (g * h) (by simpa [mul_smul] using k)

theorem smul_left (p : IsPow a n b) (g : 𝔖) : IsPow (g • a) n b := by
  induction p with
  | zero => simp
  | succ h _ k i => simpa [mul_smul] using i.succ (h * g⁻¹) (by simpa [mul_smul] using k)

theorem map {F : Type*} [FunLike F A B] [MonoidHomClass F A B] [MulActionHomClass F 𝔖 A B] (p : IsPow a n b) (φ : F) : IsPow (φ a) n (φ b) := by
  have e (a : A) (g : 𝔖) (h : g • a = a) : g • φ a = φ a := by rw [← map_smul, h]
  induction p with
  | zero => simp
  | succ h _ k i => simpa using i.succ h (by simpa using ((k.of (e _)).symm.of (e _)).symm)

theorem one [Nominal A] (a : A) : IsPow a 1 a := by simpa using IsPow.zero.succ (a := a) 1 one_apart

theorem isUnit (p : IsPow a n b) (u : IsUnit a) : IsUnit b := by
  induction p with
  | zero => simp
  | succ h _ k i => exact i.mul (by simpa)

theorem exists_smul (p : IsPow a n b) (q : IsPow a n c) : ∃ g : 𝔖, g • b = c := by
  induction p generalizing c with
  | zero => simpa [eq_comm] using q
  | succ g _ k i =>
    obtain _ | ⟨h, q, l⟩ := q
    obtain ⟨r, rfl⟩ := i q
    obtain ⟨s, e, f⟩ := k.exists_glue (g := r) (h := h * g⁻¹) (by simpa [mul_smul] using l)
    exact ⟨s, by simp [e, f, mul_smul]⟩

end IsPow

section
variable (f : Frame) {a b c : R} {m n : ℕ} [Nominal α]

def tensorPowFun (a : R) : ℕ → R
  | 0 => 1
  | n + 1 => tensorPowFun a n * fresh f n a

theorem tensorPowFun_apart (h : ∀ i < n, fresh f i a ⫫ x) : tensorPowFun f a n ⫫ x := by
  induction n with
  | zero => exact one_apart
  | succ n i => exact mul_apart (i fun i l => h i (by omega)) (h n (by omega))

def standardTensorPower (n : ℕ) : R →* R where
  toFun a := tensorPowFun f a n
  map_one' := by induction n <;> simp [tensorPowFun, *]
  map_mul' a b := by
    induction n with
    | zero => simp [tensorPowFun]
    | succ n i =>
      simp only [tensorPowFun, i, fresh_mul]
      exact (tensorPowFun_apart f fun i l => fresh_apart_fresh f l.ne b a).comm.mul_mul_mul_comm ..

@[simp] theorem standardTensorPower_zero : standardTensorPower f 0 a = 1 := rfl
theorem standardTensorPower_succ : standardTensorPower f (n + 1) a = standardTensorPower f n a * fresh f n a := rfl
@[simp] theorem tensorPower_apart (n) (a : R) : standardTensorPower f n a ⫫ f := tensorPowFun_apart f (by simp)
theorem tensorPower_apart_fresh (l : m ≤ n) (a : R) (x : α) : standardTensorPower f m a ⫫ fresh f n x := tensorPowFun_apart f fun _ _ => by apart

theorem isPow_tensorPower (n) (a : R) : IsPow a n (standardTensorPower f n a) := by
  induction n with
  | zero => simp
  | succ n i => exact i.succ _ (tensorPower_apart_fresh f le_rfl a a)

@[simp] theorem map_tensorPower {R' : Type} [NRing R'] {F : Type*} [FunLike F R R'] [MonoidHomClass F R R'] [MulActionHomClass F 𝔖 R R'] (φ : F) :
    φ (standardTensorPower f n a) = standardTensorPower f n (φ a) := by induction n <;> simp [standardTensorPower_succ, *]

theorem exists_isPow (a : R) (n : ℕ) (x : α) : ∃ b, IsPow a n b ∧ b ⫫ x :=
  let ⟨f, l⟩ := exists_frame x; ⟨_, isPow_tensorPower f n a, l.of_frame (tensorPower_apart ..)⟩

theorem exists_tensorPower_add (m n) (a : R) : ∃ b, IsPow a n b ∧ standardTensorPower f (m + n) a = standardTensorPower f m a * b ∧ b ⫫ f ∧ standardTensorPower f m a ⫫ b ∧
    ∀ k ≥ m + n, b ⫫ fresh f k a := by
  induction n with
  | zero => exact ⟨1, by simp [apart_comm (y := (1 : R))]⟩
  | succ n i =>
    obtain ⟨b, p, e, h, k, l⟩ := i
    have := tensorPower_apart_fresh f (m.le_add_right n) a a
    exact ⟨b * fresh f (m + n) a, p.succ _ (l _ le_rfl), by rw [← add_assoc, standardTensorPower_succ, e, mul_assoc], by apart, by apart,
      fun j _ => mul_apart (l j (by omega)) (by apart)⟩

theorem IsPow.mul (p : IsPow a m b) (q : IsPow a n c) (h : b ⫫ c) : IsPow a (m + n) (b * c) := by
  obtain ⟨d, r, e, -, k, -⟩ := exists_tensorPower_add default m n a
  obtain ⟨⟨g, rfl⟩, g', rfl⟩ := (isPow_tensorPower default m a).exists_smul p, r.exists_smul q
  obtain ⟨s, i, j⟩ := k.exists_glue h
  rw [← i, ← j, ← smul_mul', ← e]; exact (isPow_tensorPower ..).smul s

theorem IsPow.split (p : IsPow a (m + n) b) (h : b ⫫ z) : ∃ c d, IsPow a m c ∧ IsPow a n d ∧ c ⫫ d ∧ b = c * d ∧ c ⫫ z ∧ d ⫫ z := by
  obtain ⟨d, r, e, -, k, -⟩ := exists_tensorPower_add default m n a
  obtain ⟨g, rfl⟩ := (isPow_tensorPower default _ a).exists_smul p
  obtain ⟨s, i, j⟩ := h.exists_copy (g • standardTensorPower default m a, g • d)
  exact ⟨_, _, ((isPow_tensorPower ..).smul g).smul s, (r.smul g).smul s, (k.smul g).smul s, by rw [← i, e]; simp, prod_apart.1 j⟩

theorem IsPow.trans (p : IsPow a m b) (q : IsPow b n c) : IsPow a (m * n) c := by
  induction q with
  | zero => simp
  | succ g _ k i => exact i.mul (p.smul g) k

end

macro_rules | `(tactic| apart_close) => `(tactic| with_reducible first | exact tensorPower_apart _ _ _ | exact (tensorPower_apart _ _ _).symm)

end QuaternionForms
