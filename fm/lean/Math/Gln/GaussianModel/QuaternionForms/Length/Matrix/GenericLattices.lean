import Gln.GaussianModel.QuaternionForms.Length.Matrix.Law.Transfer

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {E E' K R ι κ μ ι' κ' : Type} [VField E] [VField E'] [OpField K] [NRing R] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  {β α : Type*} [MulAction 𝔖 β] {z : β} {s r t : ℝ}

section
variable {a : Matrix ι κ E} {b : Matrix ι μ E}

theorem mem_lat {y : ι → E} : y ∈ lat a ↔ ∃ x : κ → E, (∀ j, 0 ≤ v (x j)) ∧ a *ᵥ x = y := by
  rw [lat, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨fun j => (c j).unop, by simp, by ext; simp [mulVec, dotProduct]⟩
  · rintro ⟨x, h, rfl⟩; exact ⟨fun j => op (.mk _ (h j)), by ext; simp [mulVec, dotProduct]⟩

theorem mem_lat_one [DecidableEq ι] {y : ι → E} : y ∈ lat (1 : Matrix ι ι E) ↔ ∀ i, 0 ≤ v (y i) := by simp [mem_lat]
theorem fg_lat (a : Matrix ι κ E) : (lat a).FG := Submodule.fg_span (Set.finite_range _)

theorem lat_le_lat : lat b ≤ lat a ↔ ∃ c : Matrix κ μ E, 0 ≤ Mx.v c ∧ b = a * c := by
  rw [lat, Submodule.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, mem_lat]
  constructor
  · intro h
    choose x h k using h
    exact ⟨.of fun i j => x j i, le_v.2 fun _ _ => h _ _, Matrix.ext fun i j => (congrFun (k j) i).symm⟩
  · rintro ⟨c, h, rfl⟩ j; exact ⟨(c · j), fun _ => le_v.1 h _ _, rfl⟩

theorem lat_val_le {a : Matrix ι κ (𝒪 E)} {b : Matrix ι μ (𝒪 E)} : lat (val b) ≤ lat (val a) ↔ Mx.img b ≤ Mx.img a := by
  rw [lat_le_lat, img_le_img]
  refine ⟨fun ⟨c, h, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, v_val c, by simp [e]⟩⟩
  lift c to Matrix κ μ (𝒪 E) using h
  exact ⟨c, val_inj.1 (by rwa [val_mul])⟩

@[simp] theorem lat_fromCols : lat (fromCols a b) = lat a ⊔ lat b := by
  rw [lat, lat, lat, ← Submodule.span_union, Sum.range_eq]; rfl

theorem lat_mul (a : Matrix ι κ E) (b : Matrix κ μ E) : lat (a * b) = (lat b).map ((lin a).restrictScalars (𝒪 E)ᵐᵒᵖ) := by
  rw [lat, lat, Submodule.map_span, ← Set.range_comp]; rfl

theorem rks_le_of_lat (h : lat b ≤ lat a) (s : ℝ) : Mx.rks s b ≤ Mx.rks s a := by
  obtain ⟨c, p, rfl⟩ := lat_le_lat.1 h
  exact rks_mul_int_le p ..

theorem rks_le_of_img {a : Matrix ι κ (𝒪 E)} {b : Matrix ι μ (𝒪 E)} (h : Mx.img b ≤ Mx.img a) (s : ℝ) : Mx.rks s (val b) ≤ Mx.rks s (val a) :=
  rks_le_of_lat (lat_val_le.2 h) s

theorem rks_eq_of_lat (h : lat b = lat a) (s : ℝ) : Mx.rks s b = Mx.rks s a := (rks_le_of_lat h.le s).antisymm (rks_le_of_lat h.ge s)

end

namespace MatrixLaw
section
variable {A B F ι μ : Type} [Ring A] [Ring B] [FunLike F A B] [RingHomClass F A B] (φ : F)

theorem hom_mul (a : Matrix ι κ A) (b : Matrix κ μ A) : (a * b).map φ = a.map φ * b.map φ := by ext; simp [mul_apply]
theorem hom_add (a b : Matrix ι μ A) : (a + b).map φ = a.map φ + b.map φ := by ext; simp
theorem hom_sub (a b : Matrix ι μ A) : (a - b).map φ = a.map φ - b.map φ := by ext; simp

end

structure Good (c : K →ᵣ R) {F : Type} [OpField F] (O : Subring F) (x : R →ᵣ F) : Prop where
  const (θ) : x (c θ) ∈ O
  copy (g : 𝔖) {y} : y ∈ O → g • y ∈ O
  row {a b γ} : IsGeneric c {a, b} γ → ∃ y ∈ O, x b = (x a + x b * x (c γ)) * y

def Div (c : K →ᵣ R) (a : Matrix ι κ R) (b : Matrix ι μ R) : Prop :=
  ∀ ⦃F : Type⦄ ⦃_ : OpField F⦄ ⦃O : Subring F⦄ ⦃x⦄, Good c O x → ∃ y : Matrix κ μ F, (∀ i j, y i j ∈ O) ∧ b.map x = a.map x * y

variable {c : K →ᵣ R} {a : Matrix ι κ R} {b b' : Matrix ι μ R}

theorem Div.refl : Div c a a := fun _ _ O _ _ => by
  classical exact ⟨1, fun i j => by rw [one_apply]; split_ifs; exacts [O.one_mem, O.zero_mem], by simp⟩

theorem Div.trans {d : Matrix ι κ' R} (h : Div c a b) (k : Div c b d) : Div c a d := fun _ _ _ _ g =>
  let ⟨x, m, e⟩ := h g
  let ⟨y, n, f⟩ := k g
  ⟨x * y, fun _ _ => sum_mem fun _ _ => mul_mem (m ..) (n ..), by rw [f, e, Matrix.mul_assoc]⟩

theorem Div.sub (h : Div c a b) (k : Div c a b') : Div c a (b - b') := fun _ _ _ _ g =>
  let ⟨x, m, e⟩ := h g
  let ⟨y, n, f⟩ := k g
  ⟨x - y, fun _ _ => sub_mem (m ..) (n ..), by rw [hom_sub, f, e, Matrix.mul_sub]⟩

theorem Div.const (h : Div c a b) (γ : Matrix μ κ' K) : Div c a (b * γ.map c) := h.trans fun _ _ _ x g => ⟨(γ.map c).map x, fun _ _ => g.const _, hom_mul ..⟩

theorem Div.mul (h : Div c a b) (d : Matrix ι' ι R) : Div c (d * a) (d * b) := fun _ _ _ _ g =>
  (h g).imp fun _ k => ⟨k.1, by rw [hom_mul, hom_mul, k.2, Matrix.mul_assoc]⟩

theorem map_copy {A B : Type} [NRing A] [NRing B] (x : A →ᵣ B) (g : 𝔖) (a : Matrix ι κ A) : (g • a).map x = g • a.map x := by ext; simp

theorem Div.copy (h : Div c a b) (g : 𝔖) : Div c (g • a) (g • b) := fun _ _ _ _ k =>
  let ⟨x, m, e⟩ := h k
  ⟨g • x, fun _ _ => k.copy g (m ..), by rw [map_copy, map_copy, e, copy_mul]⟩

theorem Div.of_cols (h : ∀ j, ∃ (d : Matrix ι κ' R) (k : κ'), Div c a d ∧ ∀ i, b i j = d i k) : Div c a b := fun _ _ _ _ g => by
  choose d k h e using h
  choose y m f using fun j => h j g
  exact ⟨.of fun i j => y j i (k j), fun _ _ => m .., Matrix.ext fun i j => by rw [map_apply, e]; exact congrFun₂ (f j) i (k j)⟩

theorem Div.left {γ : Matrix μ κ K} (h : Div c (a + b * γ.map c) b) : Div c (a + b * γ.map c) a := by simpa using Div.refl.sub (h.const γ)

theorem exists_div_square [Countable α] (h : c.Serves) (a b : α → Matrix ι ι R) : ∃ γ : Matrix ι ι K, ∀ n, Div c (a n + b n * γ.map c) (b n) := by
  classical
  obtain ⟨S, d, i, e⟩ := exists_scalar c (Sum.elim a b)
  obtain ⟨γ, g⟩ := h.exists_generic (Set.countable_range d)
  have i : S.map c * S.map c = 1 := by simp [← hom_mul, i]
  refine ⟨S * diagonal (fun _ => γ) * S, fun n => ?_⟩
  have : Div c ((diagonal fun _ : ι => d (.inl n)) + (diagonal fun _ => d (.inr n)) * diagonal fun _ => c γ) (diagonal fun _ => d (.inr n)) := by
    intro _ _ O x k
    obtain ⟨y, m, f⟩ := k.row (g.mono (B := {d (.inl n), d (.inr n)}) (Set.pair_subset ⟨_, rfl⟩ ⟨_, rfl⟩))
    exact ⟨diagonal fun _ => y, fun i j => by by_cases i = j <;> simp [*], by simp [← f]⟩
  rw [← e, ← e] at this
  refine (Div.refl.const S).trans ?_
  have j (m : Matrix ι ι R) : S.map c * (S.map c * m) = m := by simp [← mul_assoc, i]
  simpa [hom_mul, mul_add, add_mul, mul_assoc, i, j] using (this.mul (S.map c)).const S

theorem exists_div [Countable α] (h : c.Serves) (a : α → Matrix ι ι R) (b : α → Matrix ι κ R) :
    ∃ γ : Matrix κ ι K, ∀ n, Div c (a n + b n * γ.map c) (b n) := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨0, fun _ _ _ _ _ _ => ⟨0, by simp, Subsingleton.elim ..⟩⟩
  let e (j : κ) : Matrix κ ι K := .of fun k _ => if k = j then 1 else 0
  have (S : Finset κ) : ∃ γ : Matrix κ ι K, ∀ j ∈ S, ∀ n, Div c (a n + b n * γ.map c) (b n * (e j).map c) := by
    induction S using Finset.induction with
    | empty => simp
    | insert j S _ k =>
      obtain ⟨γ, k⟩ := k
      obtain ⟨δ, l⟩ := exists_div_square h (fun n => a n + b n * γ.map c) fun n => b n * (e j).map c
      refine ⟨γ + e j * δ, ?_⟩
      simp only [Finset.forall_mem_insert, hom_add, hom_mul, Matrix.mul_add, ← add_assoc, ← Matrix.mul_assoc]
      exact ⟨l, fun j m n => (l n).left.trans (k j m n)⟩
  exact (this .univ).imp fun γ k n => .of_cols fun j => ⟨_, i, k j (by simp) n, by simp [e, mul_apply]⟩

theorem Div.lat (h : Div c a b) (x : R →ᵣ E) (p : ∀ θ, 0 ≤ v (x (c θ))) : lat (b.map x) ≤ lat (a.map x) := by
  refine lat_le_lat.2 ((h (O := integers E) ⟨p, by simp, fun {a b γ} g => ?_⟩).imp fun _ k => ⟨le_v.2 k.1, k.2⟩)
  let j : K →ᵣ 𝒪 E := ⟨(x.comp c).toRingHom.codRestrict (integers E) p, fun g θ => 𝒪.ext ((x.comp c).map_smul' g θ)⟩
  exact (g.transport j x (c' := 𝒪.incl E) (fun _ => rfl) (Set.image_pair ..).ge).isRow.right

theorem Div.img {F : Type} [OpField F] (h : Div c a b) (x : R →ᵣ F) : Mx.img (b.map x) ≤ Mx.img (a.map x) :=
  img_le_img.2 ((h (O := ⊤) ⟨by simp, by simp, fun g => ((g.map x).mono (Set.image_pair ..).ge).row.2.imp fun _ e => ⟨trivial, e⟩⟩).imp fun _ k => k.2)

theorem Div.same {γ : Matrix μ κ K} (h : Div c (a + b * γ.map c) b) : SameImg c (a + b * γ.map c) (fromCols a b) := by
  classical
  have k : Div c (fromCols a b) (a + b * γ.map c) := by
    simpa [fromRows_map, fromCols_mul_fromRows] using (Div.refl (c := c) (a := fromCols a b)).const (fromRows 1 γ)
  exact ⟨fun x p => (k.lat x p).antisymm (by simp [fromCols_map, h.lat x p, h.left.lat x p]),
    fun x => (k.img x).antisymm (by simp [fromCols_map, h.img x, h.left.img x])⟩

theorem exists_like_square (c : K →ᵣ R) (a : Matrix ι ι R) : ∃ b : R, ∀ (E : Type) [VField E] (x : R →ᵣ 𝒪 E), Like (val (a.map x)) (x b : E) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, fun E _ x => ⟨by simp [Subsingleton.elim a 0]⟩⟩
  obtain ⟨e, P, -, -, f, h, -⟩ := exists_full K ι a
  refine ⟨pack (P.map c) (P.map c) a, fun E _ x => ?_⟩
  rw [map_pack, ← 𝒪.incl_apply, map_pack]
  exact like_pack ((f.map _).map _) _ (x.apart (c.apart (h.symm.of fun g k => by rw [← val_copy, ← map_copy, k]).symm))

end MatrixLaw

variable {c : K →ᵣ R}

theorem SameImg.point {a : Matrix ι κ R} {b : Matrix ι μ R} (h : SameImg c a b) (x : R →ᵣ 𝒪 E) : Mx.img (a.map x) = Mx.img (b.map x) :=
  have := h.valued ((𝒪.incl E).comp x) (by simp)
  le_antisymm (lat_val_le.1 this.le) (lat_val_le.1 this.ge)

theorem SameImg.rks {a : Matrix ι κ R} {b : Matrix ι μ R} (h : SameImg c a b) (x : R →ᵣ 𝒪 E) (s : ℝ) :
    Mx.rks s (val (a.map x)) = Mx.rks s (val (b.map x)) := rks_eq_of_lat (h.valued ((𝒪.incl E).comp x) (by simp)) s

theorem exists_row_ring [Countable α] (h : c.Serves) {a : α → Matrix ι ι R} {b : α → Matrix ι κ R} (p : (a, b) ⫫ z) :
    ∃ γ : Matrix κ ι K, γ ⫫ z ∧ ∀ n, SameImg c (a n + b n * γ.map c) (fromCols (a n) (b n)) := by
  obtain ⟨γ, k⟩ := exists_div h a b
  obtain ⟨g, e, q⟩ := p.exists_copy γ
  simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at e
  exact ⟨_, q, fun n => Div.same (by simpa only [smul_add, copy_mul, map_copy, e] using (k n).copy g)⟩

theorem exists_square_ring (h : c.Serves) (b : Matrix ι κ R) : ∃ γ : Matrix κ ι K, SameImg c (b * γ.map c) b := by
  obtain ⟨γ, k⟩ := exists_div h 0 fun _ : Unit => b
  have k : Div c (b * γ.map c) b := by simpa using k ()
  have l : Div c b _ := Div.refl.const γ
  exact ⟨γ, fun x p => (l.lat x p).antisymm (k.lat x p), fun x => (l.img x).antisymm (k.img x)⟩

theorem exists_rows [Countable α] (a : α → Matrix ι ι E) (b : α → Matrix ι κ E) :
    ∃ γ : Matrix κ ι E, (∀ i j, γ i j ∈ consts E) ∧ ∀ n, lat (a n + b n * γ) = lat (a n) ⊔ lat (b n) :=
  let ⟨γ, k⟩ := exists_div (CField.serves E) a b
  ⟨γ.map (Const.incl E).toNHom, fun i j => (γ i j).mem, fun n => ((k n).same.valued (.id E) fun θ => v_const_nonneg θ.mem).trans lat_fromCols⟩

theorem exists_row (a : Matrix ι ι E) (b : Matrix ι κ E) : ∃ γ : Matrix κ ι E, (∀ i j, γ i j ∈ consts E) ∧ lat (a + b * γ) = lat a ⊔ lat b := by
  simpa using exists_rows (fun _ : Unit => a) fun _ => b

theorem v_const {ι κ : Type} {γ : Matrix ι κ E} (h : ∀ i j, γ i j ∈ consts E) : 0 ≤ Mx.v γ := le_v.2 fun i j => v_const_nonneg (h i j)

theorem exists_column (a : Matrix ι ι E) (b : Matrix κ ι E) : ∃ γ : Matrix ι κ E, (∀ i j, γ i j ∈ consts E) ∧
    ∃ (x : Matrix ι ι E) (y : Matrix κ ι E), 0 ≤ Mx.v x ∧ 0 ≤ Mx.v y ∧ a = x * (a + γ * b) ∧ b = y * (a + γ * b) := by
  classical
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨0, by simp, 0, 0, by simp, by simp, Subsingleton.elim .., Subsingleton.elim ..⟩
  let c := (Const.incl E).toNHom
  have p {ι κ : Type} (γ : Matrix ι κ (Const E)) : 0 ≤ Mx.v (γ.map c) := v_const fun i j => (γ i j).mem
  have sq (a b : Matrix ι ι E) : ∃ (γ : Matrix ι ι (Const E)) (y : Matrix ι ι E), 0 ≤ Mx.v y ∧ y * (a + γ.map c * b) = b := by
    obtain ⟨S, d, i, e⟩ := exists_scalar c ![a, b]
    have i : S.map c * S.map c = 1 := by simp [← hom_mul, i]
    have j (m : Matrix ι ι E) : S.map c * (S.map c * m) = m := by simp [← mul_assoc, i]
    obtain ⟨γ, -, -, -, y, -, l, -, h⟩ := exists_column_apart (a := d 0) (b := d 1) (z := (1 : E)) one_apart.symm one_apart.symm
    have h : (diagonal fun _ : ι => y) * ((diagonal fun _ => d 0) + (diagonal fun _ => c γ) * diagonal fun _ => d 1) = diagonal fun _ => d 1 := by
      simp [c, ← h]
    refine ⟨S * diagonal (fun _ => γ) * S, _, v_mid (p S) (p S) (le_v_diagonal.2 fun _ => l), ?_⟩
    rw [← e, ← e] at h
    simpa [hom_mul, mul_add, add_mul, mul_assoc, i, j] using congrArg (S.map c * · * S.map c) h
  have left {κ : Type} [Fintype κ] {a : Matrix ι ι E} {b y : Matrix κ ι E} {γ : Matrix ι κ (Const E)} (l : 0 ≤ Mx.v y) (h : y * (a + γ.map c * b) = b) :
      ∃ x : Matrix ι ι E, 0 ≤ Mx.v x ∧ x * (a + γ.map c * b) = a :=
    ⟨_, le_v_sub v_one (v_mul_nonneg (p γ) l), by simp [sub_mul, Matrix.mul_assoc, h]⟩
  let e (j : κ) : Matrix ι κ (Const E) := .of fun _ k => if k = j then 1 else 0
  have (S : Finset κ) : ∃ γ : Matrix ι κ (Const E), ∀ j ∈ S, ∃ y : Matrix ι ι E, 0 ≤ Mx.v y ∧ y * (a + γ.map c * b) = (e j).map c * b := by
    induction S using Finset.induction with
    | empty => simp
    | insert j S _ k =>
      obtain ⟨γ, k⟩ := k
      obtain ⟨δ, y, l, h⟩ := sq (a + γ.map c * b) ((e j).map c * b)
      obtain ⟨x, l', h'⟩ := left l h
      refine ⟨γ + δ * e j, ?_⟩
      simp only [Finset.forall_mem_insert, hom_add, hom_mul, Matrix.add_mul, ← add_assoc, Matrix.mul_assoc]
      exact ⟨⟨y, l, h⟩, fun j m => let ⟨w, p, q⟩ := k j m; ⟨_, v_mul_nonneg p l', by rw [mul_assoc, h', q]⟩⟩
  obtain ⟨γ, h⟩ := this .univ
  choose y l h using fun j => h j (Finset.mem_univ j)
  have l : 0 ≤ Mx.v (.of fun j => y j i) := le_v.2 fun j _ => le_v.1 (l j) _ _
  have h : Matrix.of (y · i) * (a + γ.map c * b) = b := Matrix.ext fun j k => (congrFun₂ (h j) i k).trans (by simp [e, mul_apply])
  obtain ⟨x, l', h'⟩ := left l h
  exact ⟨γ.map c, fun i j => (γ i j).mem, _, _, l', l, h'.symm, h.symm⟩

theorem exists_like_ring (h : c.Serves) {a : Matrix ι κ R} (p : a ⫫ z) :
    ∃ b : R, b ⫫ z ∧ ∀ (E : Type) [VField E] (x : R →ᵣ 𝒪 E), Like (val (a.map x)) (x b : E) := by
  obtain ⟨γ, k⟩ := exists_square_ring h a
  obtain ⟨b, l⟩ := exists_like_square c (a * γ.map c)
  obtain ⟨g, -, q⟩ := p.exists_copy b
  exact ⟨_, q, fun E _ x => ⟨fun s => by rw [← k.rks, (l E x).rks]; simp⟩⟩

theorem exists_rks_ring (c : K →ᵣ R) (a : Matrix ι κ R) :
    ∃ (n : ℕ) (b : R), 0 < n ∧ ∀ (E : Type) [VField E] (x : R →ᵣ 𝒪 E) (s), Mx.rks s (val (a.map x)) = n * rks s (x b : E) := by
  obtain ⟨n, _, _, -⟩ := exists_fits ι κ κ
  obtain ⟨b, l⟩ := exists_like_square c (pad (Fin (n + 1)) a)
  exact ⟨n + 1, b, n.succ_pos, fun E _ x s => by simpa only [val, map_pad, rks_pad, Fintype.card_fin] using (l E x).rks s⟩

theorem rks_eq_of_pt (c : K →ᵣ R) {x : R →ᵣ 𝒪 E} {y : R →ᵣ 𝒪 E'} (h : x.pt = y.pt) (a : Matrix ι κ R) (s : ℝ) :
    Mx.rks s (val (a.map x)) = Mx.rks s (val (a.map y)) := by
  obtain ⟨n, b, -, l⟩ := exists_rks_ring c a
  rw [l, l, rks_eq_of_lenTo (x b).v_nonneg (y b).v_nonneg fun s _ => congrArg (Pt.lenTo · s b) h]

theorem exists_like (a : Matrix ι κ E) : ∃ c, Like a c ∧ v c = Mx.v a := by
  classical
  cases isEmpty_or_nonempty ι
  · exact ⟨0, ⟨by simp [Subsingleton.elim a 0]⟩, by simp [Subsingleton.elim a 0]⟩
  obtain ⟨γ, k⟩ := exists_square_ring (CField.serves E) a
  have l s := (rks_eq_of_lat (k.valued (.id E) fun θ => v_const_nonneg θ.mem).symm s).trans ((like_toOp _).rks s)
  exact ⟨_, ⟨l⟩, v_of_rks (by simp) l⟩

theorem exists_eq_lat {X : Submodule (𝒪 E)ᵐᵒᵖ (ι → E)} (g : X.FG) : ∃ a : Matrix ι ι E, X = lat a := by
  obtain ⟨n, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  obtain ⟨γ, k⟩ := exists_square_ring (CField.serves E) (.of fun i j => f j i)
  exact ⟨_, (k.valued (.id E) fun θ => v_const_nonneg θ.mem).symm⟩

end QuaternionForms.Mx
