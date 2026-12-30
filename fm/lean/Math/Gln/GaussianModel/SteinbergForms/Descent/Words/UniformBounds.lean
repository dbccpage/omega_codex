import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

namespace SteinbergForms.ModuleWords
open GaussianFoundations Lin.Sub Finset
variable {ι κ α : Type*} {u v f g k f' g' : ι → ℝ}

def Small (u f : ι → ℝ) : Prop := ∃ C ≥ 0, ∀ i, f i ≤ C * |u i|

namespace Small

theorem of_le (h : ∀ i, f i ≤ u i) : Small u f := ⟨1, zero_le_one, fun i => by simpa using (h i).trans (le_abs_self _)⟩
theorem of_nonpos (h : ∀ i, f i ≤ 0) : Small u f := ⟨0, le_rfl, by simpa⟩
theorem mono (h : Small u f) (l : ∀ i, g i ≤ f i) : Small u g := h.imp fun _ h => ⟨h.1, fun i => (l i).trans (h.2 i)⟩
theorem comp (h : Small u f) (p : κ → ι) : Small (fun i => u (p i)) fun i => f (p i) := h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩

theorem add : Small u f → Small u g → Small u fun i => f i + g i
  | ⟨a, p, h⟩, ⟨b, q, k⟩ => ⟨a + b, add_nonneg p q, fun i => by linarith [h i, k i]⟩

theorem sum {s : Finset α} {f : α → ι → ℝ} (h : ∀ a ∈ s, Small u (f a)) : Small u fun i => ∑ a ∈ s, f a i := by
  simpa [Finset.sum_fn] using sum_induction f (Small u) (fun _ _ => add) (of_nonpos fun _ => le_rfl) h

theorem mul (h : Small u f) (b : Small v g) (p : ∀ i, 0 ≤ g i) : Small (fun i => u i * v i) fun i => f i * g i :=
  have ⟨a, x, h⟩ := h; have ⟨c, y, b⟩ := b
  ⟨a * c, mul_nonneg x y, fun i => (mul_le_mul (h i) (b i) (p i) (by positivity)).trans_eq (by rw [abs_mul]; ring)⟩

theorem mul' (h : Small u f) (b : Small v g) (p : ∀ i, 0 ≤ f i) : Small (fun i => u i * v i) fun i => f i * g i := by
  simpa only [mul_comm] using b.mul h p

theorem const_mul (h : Small u f) {c : ℝ} (p : 0 ≤ c) : Small u fun i => c * f i :=
  have ⟨a, x, h⟩ := h; ⟨c * a, mul_nonneg p x, fun i => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h i) p⟩

theorem weaken (h : Small u f) (l : ∀ i, |u i| ≤ |v i|) : Small v f :=
  h.imp fun _ h => ⟨h.1, fun i => (h.2 i).trans (mul_le_mul_of_nonneg_left (l i) h.1)⟩

theorem cast (h : Small u f) (e : ∀ i, u i = v i := by intro; ring) : Small v f := funext e ▸ h

theorem sigma {β : ι → Type*} [∀ i, Finite (β i)] [∀ i, Nonempty (β i)] {f : ∀ i, β i → ℝ} (h : ∀ b : ∀ i, β i, Small u fun i => f i (b i)) :
    Small (fun p : Σ i, β i => u p.1) fun p => f p.1 p.2 := by
  choose b m using fun i => Finite.exists_max (f i)
  exact ((h b).comp Sigma.fst).mono fun p => m _ _

theorem mean {β : ι → Type*} [∀ i, Fintype (β i)] {f p : ∀ i, β i → ℝ} (h : Small (fun p : Σ i, β i => u p.1) fun p => f p.1 p.2)
    (n : ∀ i b, 0 ≤ p i b) : Small (fun i => (∑ b, p i b) * u i) fun i => ∑ b, p i b * f i b := h.imp fun C h => ⟨h.1, fun i => by
  rw [abs_mul, abs_of_nonneg (sum_nonneg fun b _ => n i b), mul_left_comm, sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h.2 ⟨i, b⟩) (n i b)⟩

end Small

structure Near (u f g : ι → ℝ) : Prop where
  le : Small u fun i => f i - g i
  ge : Small u fun i => g i - f i

namespace Near

theorem of_eq (e : ∀ i, f i = g i) : Near u f g := ⟨.of_nonpos (by simp [e]), .of_nonpos (by simp [e])⟩
theorem refl (f) : Near u f f := of_eq fun _ => rfl
theorem symm (h : Near u f g) : Near u g f := ⟨h.ge, h.le⟩
theorem comp (h : Near u f g) (p : κ → ι) : Near (fun i => u (p i)) (fun i => f (p i)) fun i => g (p i) := ⟨h.le.comp p, h.ge.comp p⟩
theorem cast (h : Near u f g) (e : ∀ i, u i = v i := by intro; ring) : Near v f g := funext e ▸ h
theorem weaken (h : Near u f g) (l : ∀ i, |u i| ≤ |v i|) : Near v f g := ⟨h.le.weaken l, h.ge.weaken l⟩

theorem congr (h : Near u f g) (e : ∀ i, f' i - g' i = f i - g i) : Near u f' g' :=
  ⟨h.le.mono fun i => (e i).le, h.ge.mono fun i => by linarith [e i]⟩

theorem add (h : Near u f g) (k : Near u f' g') : Near u (fun i => f i + f' i) fun i => g i + g' i :=
  ⟨(h.le.add k.le).mono fun _ => by linarith, (h.ge.add k.ge).mono fun _ => by linarith⟩

theorem sub (h : Near u f g) (k : Near u f' g') : Near u (fun i => f i - f' i) fun i => g i - g' i := (h.add k.symm).congr fun _ => by ring
theorem trans (h : Near u f g) (l : Near u g k) : Near u f k := (h.add l).congr fun _ => by ring

theorem sum {s : Finset α} {f g : α → ι → ℝ} (h : ∀ a ∈ s, Near u (f a) (g a)) : Near u (fun i => ∑ a ∈ s, f a i) fun i => ∑ a ∈ s, g a i :=
  ⟨by simpa using Small.sum fun a m => (h a m).le, by simpa using Small.sum fun a m => (h a m).ge⟩

theorem mul (h : Near u f g) (b : Small v k) (p : ∀ i, 0 ≤ k i) : Near (fun i => u i * v i) (fun i => f i * k i) fun i => g i * k i :=
  ⟨by simpa [sub_mul] using h.le.mul b p, by simpa [sub_mul] using h.ge.mul b p⟩

theorem mul' (h : Near u f g) (b : Small v k) (p : ∀ i, 0 ≤ k i) : Near (fun i => v i * u i) (fun i => k i * f i) fun i => k i * g i := by
  simpa only [mul_comm] using h.mul b p

theorem abs (h : Near u f g) : Small u fun i => |f i - g i| :=
  have ⟨a, p, x⟩ := h.le; have ⟨b, q, y⟩ := h.ge
  ⟨a + b, add_nonneg p q, fun i => abs_sub_le_iff.2 (by constructor <;> nlinarith [x i, y i, abs_nonneg (u i)])⟩

theorem of_abs (h : Small u fun i => |f i - g i|) : Near u f g := ⟨h.mono fun _ => le_abs_self _, h.mono fun _ => (le_abs_self _).trans_eq (abs_sub_comm ..)⟩

theorem const_mul (h : Near u f g) (c : ℝ) : Near u (fun i => c * f i) fun i => c * g i :=
  of_abs (by simpa [← mul_sub] using h.abs.const_mul (abs_nonneg c))

theorem small (h : Near u f g) (s : Small u g) : Small u f := (h.le.add s).mono (by simp)

theorem mean {β : ι → Type*} [∀ i, Fintype (β i)] {f g p : ∀ i, β i → ℝ} (h : Near (fun p : Σ i, β i => u p.1) (fun p => f p.1 p.2) fun p => g p.1 p.2)
    (n : ∀ i b, 0 ≤ p i b) : Near (fun i => (∑ b, p i b) * u i) (fun i => ∑ b, p i b * f i b) fun i => ∑ b, p i b * g i b :=
  ⟨by simpa [mul_sub] using Small.mean (f := fun i b => f i b - g i b) h.le n, by simpa [mul_sub] using Small.mean (f := fun i b => g i b - f i b) h.ge n⟩

end Near

variable {Ω : Lin} [Ranked Ω] {n m : Type} [Finite n] [Finite m] {X Y Z X' Y' : ι → Ω.Sub n}

def Under (u : ι → ℝ) (X Y : ι → Ω.Sub n) : Prop := Small u fun i => exc (X i) (Y i)

namespace Under

theorem of_le (h : ∀ i, X i ≤ Y i) : Under u X Y := Small.of_nonpos fun i => (excess_eq_zero₂.2 (h i)).le
theorem refl (X : ι → Ω.Sub n) : Under u X X := of_le fun _ => le_rfl
theorem trans (h : Under u X Y) (k : Under u Y Z) : Under u X Z := (Small.add h k).mono fun _ => excess_triangle₄ ..
theorem left (h : Under u X Y) (l : ∀ i, Z i ≤ X i) : Under u Z Y := (of_le l).trans h
theorem right (h : Under u X Y) (l : ∀ i, Y i ≤ Z i) : Under u X Z := h.trans (of_le l)
theorem sup_le (h : Under u X Z) (k : Under u Y Z) : Under u (fun i => X i ⊔ Y i) Z := (Small.add h k).mono fun _ => excess_sup_le₂ ..
theorem le_inf (h : Under u X Y) (k : Under u X Z) : Under u X fun i => Y i ⊓ Z i := (Small.add h k).mono fun _ => excess_inf_le₂ ..
theorem sup (h : Under u X Y) (k : Under u X' Y') : Under u (fun i => X i ⊔ X' i) fun i => Y i ⊔ Y' i := (Small.add h k).mono fun _ => excess_sup_sup ..
theorem inf (h : Under u X Y) (k : Under u X' Y') : Under u (fun i => X i ⊓ X' i) fun i => Y i ⊓ Y' i := (Small.add h k).mono fun _ => excess_inf_inf ..

theorem finsetSup {s : Finset α} {X : α → ι → Ω.Sub n} (h : ∀ a ∈ s, Under u (X a) Y) : Under u (fun i => s.sup (X · i)) Y := by
  convert sup_induction (p := (Under u · Y)) (of_le fun _ => bot_le) (fun _ a _ => a.sup_le) h; rw [Finset.sup_apply]

theorem image (h : Under u X Y) (f : ι → Ω.Map n m) : Under u (fun i => (f i).image (X i)) fun i => (f i).image (Y i) :=
  Small.mono h fun _ => Lin.Map.excess_image_le₄ ..

theorem le_preimage {f : ι → Ω.Map n m} {Y : ι → Ω.Sub m} (h : Under u (fun i => (f i).image (X i)) Y) : Under u X fun i => (f i).preimage (Y i) :=
  Small.mono h fun i => (excess_mono₃ ((f i).gc.le_u_l _) le_rfl).trans (Lin.Map.excess_preimage_le₄ ..)

end Under
end SteinbergForms.ModuleWords
