import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.LargerField

namespace FormsAsCovers.Summit.Near.Copy

open GaussianFoundations.Laurent QuaternionForms Matrix Filter Topology
open GaussianFoundations.TestsBoundedBy (odd)

variable {K L α β γ ι : Type} [OpField K] [OpField L] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] [DecidableEq ι]

omit [Fintype α] in
theorem img_fromCols (a : Matrix α β L) (b : Matrix α γ L) : Mx.img (fromCols a b) = Mx.img a ⊔ Mx.img b := by
  ext v; simp only [Submodule.mem_sup, Mx.mem_img, exists_exists_eq_and]
  exact ⟨fun ⟨x, e⟩ => ⟨_, _, (fromCols_mulVec ..).symm.trans e⟩, fun ⟨x, y, e⟩ => ⟨_, (fromCols_mulVec_sumElim ..).trans e⟩⟩

omit [Fintype α] in
theorem img_mul_le (a : Matrix α β L) (b : Matrix β γ L) : Mx.img (a * b) ≤ Mx.img a := Mx.img_mul a b ▸ LinearMap.map_le_range

theorem dvd_of_dvd_of_norm_le {x y : L} (h : x ∣ y) (l : ‖x‖ ≤ ‖y‖) : y ∣ x := by
  obtain ⟨c, rfl⟩ := h
  let m (x : L) : Matrix Unit Unit L := diagonal fun _ => x
  have := Grand.Lift.eq_of_rank (Mx.fg_img _) (Mx.fg_img _) (img_mul_le (m x) (m c)) (by simpa [m] using l)
  obtain ⟨v, e⟩ := Mx.mem_img.1 (this.ge (Mx.mem_img.2 ⟨1, rfl⟩))
  exact ⟨v (), by simpa [m, mulVec_diagonal] using (congrFun e ()).symm⟩

variable (L ι) in
structure Units where
  u : ι → ι → L
  mul (i j k l) : u i j * u k l = if j = k then u i l else 0
  sum : ∑ i, u i i = 1

namespace Units

abbrev map (U : Units K ι) (f : K →+* L) : Units L ι := ⟨fun i j => f (U.u i j), by simp [← map_mul, U.mul, apply_ite f], by simp [← map_sum, U.sum]⟩

variable (U : Units L ι) (p : α ↪ ι) (q : β ↪ ι) {x : Matrix β α L} {e e' v : L}

def left : Matrix α ι L := .of fun a i => U.u i (p a)

def right : Matrix ι α L := .of fun i a => U.u (p a) i

def fold (x : Matrix β α L) : L := ∑ a, ∑ b, U.u (q b) (p a) * x b a

def unfold (e : L) : Matrix α α L := U.left p * diagonal (fun _ : ι => e) * U.right p

omit [Fintype γ] in
theorem left_right (y : Matrix α γ L) : U.left p * (U.right p * y) = y := by
  classical
  rw [← Matrix.mul_assoc, show U.left p * U.right p = 1 by ext; simp [mul_apply, left, right, U.mul, U.sum, one_apply], Matrix.one_mul]

variable {U p q}

theorem right_left (c : ∀ a b i j, Commute (x b a) (U.u i j)) : U.right q * x * U.left p = diagonal fun _ : ι => U.fold p q x := by
  ext i j; simp only [mul_apply, left, right, of_apply, Finset.sum_mul, (c ..).right_comm, U.mul, diagonal_apply]; split <;> simp [fold]

theorem mul_left (c : ∀ a b i j, Commute (x b a) (U.u i j)) (e) : x * (U.left p * diagonal fun _ : ι => e) = U.left q * diagonal fun _ : ι => U.fold p q x * e := by
  rw [← diagonal_mul_diagonal, ← right_left c]; simp only [Matrix.mul_assoc, left_right]

variable (U q) in
def Fits (v : L) : Prop := U.right q * (U.left q * diagonal fun _ : ι => v) = diagonal fun _ : ι => v

theorem fits_fold (c : ∀ a b i j, Commute (x b a) (U.u i j)) (e) : U.Fits q (U.fold p q x * e) := by
  rw [Fits, ← mul_left c, ← Matrix.mul_assoc, ← Matrix.mul_assoc, right_left c, diagonal_mul_diagonal]

theorem Fits.img (h : U.Fits q e) (i : e * e = e) : Mx.img (U.unfold q e) = Mx.img (U.left q * diagonal fun _ : ι => e) :=
  (img_mul_le ..).antisymm (le_trans (by rw [Matrix.mul_assoc _ (U.right q), h, Matrix.mul_assoc, diagonal_mul_diagonal, i]) (img_mul_le _ (U.left q * diagonal fun _ : ι => e)))

omit [Fintype β] in
theorem img_mono (h : e ∣ v) : Mx.img (U.left q * diagonal fun _ : ι => v) ≤ Mx.img (U.left q * diagonal fun _ : ι => e) := by
  obtain ⟨c, rfl⟩ := h; rw [← diagonal_mul_diagonal, ← Matrix.mul_assoc]; exact img_mul_le ..

theorem Fits.maps (h : U.Fits q e) (i : e * e = e) (c : ∀ a b i j, Commute (x b a) (U.u i j)) (k : e ∣ U.fold p q x * e') :
    Mx.img (x * U.unfold p e') ≤ Mx.img (U.unfold q e) := by
  rw [h.img i, unfold, ← Matrix.mul_assoc, mul_left (q := q) c]; exact (img_mul_le ..).trans (img_mono k)

theorem Fits.rank (h : U.Fits q e) (i : e * e = e) (c : ∀ a b i j, Commute (x b a) (U.u i j)) (k : QuaternionForms.img (U.fold p q x) ⊔ QuaternionForms.img e = QuaternionForms.img v) :
    Mx.rk (fromCols x (U.unfold q e)) = Fintype.card ι * ‖v‖ := by
  obtain ⟨a, b, sum⟩ := mem_img_sup_img.1 (k.ge (mem_img.2 dvd_rfl))
  have fits : U.Fits q v := by
    have := congrArg (· * diagonal fun _ : ι => b) h
    simp only [Matrix.mul_assoc, diagonal_mul_diagonal] at this
    rw [Fits, sum, ← diagonal_add, Matrix.mul_add, Matrix.mul_add, fits_fold c, this]
  have : Mx.img (fromCols x (U.unfold q e)) = Mx.img (U.left q * diagonal fun _ : ι => v) := by
    rw [img_fromCols, h.img i]
    refine (sup_le (le_trans ?_ (img_mono ((img_le_img.1 (le_sup_left.trans k.le)).mul_right 1))) (img_mono (img_le_img.1 (le_sup_right.trans k.le)))).antisymm ?_
    · classical
      rw [← mul_left c]; exact le_trans (by simp only [diagonal_one, Matrix.mul_assoc, Matrix.one_mul, left_right]; simp) (img_mul_le _ (U.right p * (1 : Matrix α α L)))
    rintro _ ⟨w, rfl⟩
    change _ *ᵥ w ∈ _
    rw [sum, ← diagonal_add, Matrix.mul_add, add_mulVec, ← mul_left c]
    exact Submodule.add_mem_sup (img_mul_le _ _ ⟨w, rfl⟩) (img_mono (dvd_mul_right ..) ⟨w, rfl⟩)
  rw [Mx.rk, this]
  exact ((Mx.rk_mul_le_right ..).antisymm ((congrArg Mx.rk fits).ge.trans (Mx.rk_mul_le_right ..))).trans (by simp)

variable (U p q) in
theorem card_mul_fold (c : ∀ a b i j, Commute (x b a) (U.u i j)) : Fintype.card ι * ‖U.fold p q x‖ = Mx.rk x := by
  classical
  have : Mx.rk (U.right q * x * U.left p) = Mx.rk x := ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)).antisymm <|
    le_trans (by simp only [Matrix.mul_assoc, left_right]; simp) ((Mx.rk_mul_le_right (U.left q) _).trans (Mx.rk_mul_le_left _ (U.right p * (1 : Matrix α α L))))
  rw [right_left c] at this; simpa using this

variable (U) in
theorem card_mul_norm (i) : Fintype.card ι * ‖U.u i i‖ = 1 := by simpa [fold] using! U.card_mul_fold (α := Unit) (.punit i) (.punit i) (x := 1) (by simp)

end Units

theorem rk_map (C : Copy K) (x : Matrix α β K) : Mx.rk (x.map C.T) = Mx.rk x := by
  obtain ⟨_, _, h⟩ := Grand.Lift.exists_rk_eq (K := K) ⟨.id K, fun _ _ => rfl⟩ x
  rw [h, RamanujanBound.norm_ringHom]; exact (h (.id K)).symm

open Grand.Lift Grand.Variety in
theorem exists_limit {J : Type} {I : J → Type} [∀ j, Fintype (I j)] (C : ℕ → Copy K) (z : ∀ n j, Matrix (I j) (I j) (C n).L) (o : ∀ n j a b, Lies (.range odd) (z n j a b)) :
    ∃ (D : Copy K) (Z : ∀ j, Matrix (I j) (I j) D.L), (∀ j a b, Lies (.range odd) (Z j a b)) ∧ ∀ j k (x : Matrix (I k) (I j) K),
      ((∀ᶠ n in atTop, Mx.img (x.map (C n).T * z n j) ≤ Mx.img (z n k)) → Mx.img (x.map D.T * Z j) ≤ Mx.img (Z k)) ∧
      ∀ r, (∀ᶠ n in atTop, Mx.rk (fromCols (x.map (C n).T) (z n k)) = r) → Mx.rk (fromCols (x.map D.T) (Z k)) = r := by
  obtain ⟨L, _, ⟨φ⟩⟩ := exists_ultra (C · |>.L)
  let i : K →ₒ L := ⟨φ.toRingHom.comp (RingHom.pi fun n => (C n).j.toRingHom),
    fun g x => (congrArg φ.toNHom (funext fun n => map_smul (C n).j g x)).trans (map_smul φ.toNHom g _), RamanujanBound.norm_ringHom _⟩
  have lies {S} {x : ∀ n, (C n).L} (h : ∀ n, Lies S (x n)) : Lies S (φ.toNHom x) := by
    choose T l c o using h
    exact φ.toNHom.lies ⟨⋃ n, T n, Set.iUnion_subset l, Set.countable_iUnion c, fun g f => funext fun n => o n g fun _ m => f _ (Set.mem_iUnion_of_mem n m)⟩
  refine ⟨⟨L, i, φ.toRingHom.comp (RingHom.pi (C · |>.T)), fun a => (congrArg φ.toNHom (funext fun n => ((C n).const a).trans (map_ev ..).symm)).trans (map_ev i a),
    fun o => lies fun n => (C n).lies o⟩, fun j => .of fun a b => φ.toNHom (z · j a b), fun _ _ _ => lies fun _ => o .., fun j k x => ⟨fun h => ?_, fun r h => ?_⟩⟩
  · have (b) (n) : ∃ w, Mx.img (x.map (C n).T * z n j) ≤ Mx.img (z n k) → z n k *ᵥ w = ((x.map (C n).T * z n j) · b) := by
      classical
      by_cases l : Mx.img (x.map (C n).T * z n j) ≤ Mx.img (z n k); swap; exact ⟨0, (absurd · l)⟩
      exact (Mx.mem_img.1 (l (Mx.mem_img.2 ⟨_, mulVec_single_one _ b⟩))).imp fun _ e _ => e
    choose w e using this
    refine le_trans (congrArg Mx.img (ext fun a b => ?_)).ge (img_mul_le _ (.of fun a b => φ.toNHom (w b · a)))
    have := φ.congr (x := ∑ c, (z · k a c) * (w b · c)) (y := ∑ c, (C · |>.T (x a c)) * (z · j c b)) (h.mono fun n l => by simpa using! congrFun (e b n l) a)
    simp only [map_sum, map_mul] at this; exact this
  refine .trans (congrArg Mx.rk ?_) (tendsto_nhds_unique (φ.tendsto_rk (C · |>.j) fun a b n => fromCols (x.map (C n).T) (z n k) a b)
    (tendsto_nhds_of_eventually_eq (Nat.hyperfilter_le_atTop h)))
  ext _ (_ | _) <;> rfl

end FormsAsCovers.Summit.Near.Copy
