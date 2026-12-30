import Gln.GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.InvariantFormulas

noncomputable section
namespace FormsAsCovers.Labels.True
open CategoryTheory Limits Pretriangulated RamanujanBound FormsAsCovers.Hall.Angles Twists Finset

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {J : Type} [Fintype J] {A B N P Q M : D}

section
variable (F : RankFn D) {f : A ⟶ N} {h : N ⟶ Q} {b : B ⟶ N} {p : N ⟶ P}
set_option linter.unusedSectionVars false

theorem r_triangle (t : IsTri f h) (x : B ⟶ N) (q : N ⟶ P) : F.r (x ≫ q) ≤ F.r (x ≫ h) + F.r (f ≫ q) := by
  obtain ⟨_, k, o⟩ := IsTri.cocone (x ≫ h)
  obtain ⟨v, e⟩ := t.lift (k ≫ x) (by simpa using o.zero)
  grw [r_le_left F o, ← reassoc_of% e, F.right v, add_comm]

theorem r_swap (t : IsTri f h) (t' : IsTri b p) : F.r (b ≫ h) + F.r f ≤ F.r b + F.r (f ≫ p) := by
  obtain ⟨_, k, o⟩ := IsTri.cocone (f ≫ p)
  obtain ⟨v, e⟩ := t'.lift (k ≫ f) (by simpa using o.zero)
  have := F.frobenius v b h
  rw [reassoc_of% e, e, Chart.r_pullback F o, t.zero, comp_zero, F.zero] at this
  linarith

theorem r_row (t : IsTri f h) (t' : IsTri b p) {e : N ⟶ N} (i : e ≫ e = e) :
    F.r (b ≫ e ≫ h) + F.r (f ≫ e) ≤ F.r (b ≫ e) + F.r (f ≫ e ≫ p) + F.r (f ≫ e ≫ h) := by
  obtain ⟨_, u, o⟩ := IsTri.cone (f ≫ e)
  obtain ⟨_, v, o'⟩ := IsTri.cone (b ≫ e)
  have x := r_triangle F o (b ≫ e) h
  have y := r_swap F o o'
  have z := r_triangle F t' (f ≫ e) (e ≫ v)
  have w := o'.zero
  simp only [Category.assoc, reassoc_of% i] at x y z w
  rw [w, F.zero] at z
  linarith

end

variable {σ : Stability D} {β l γ ρ : ℝ} {size : ℝ → ℕ} {W : Twists σ J β size} {f : A ⟶ W.total M} {h : W.total M ⟶ Q}

local notation "r" => RankFn.r (Stability.rankFn σ 0)

omit [IsTriangulated D] in
@[reassoc] theorem act_act {a b c : J} (s : W.T a ⟶ W.T b) (t : W.T b ⟶ W.T c) : W.act M s ≫ W.act M t = W.act M (s ≫ t) := by simp [act]

theorem r_rows (reg : W.Regular M) (C : W.Good M) (a : J) : r (W.rows C.ι ≫ W.act M (𝟙 (W.T a))) = Shear.rank σ ((W.T a).obj C.obj) := by
  simp only [Twists.rows, act, biproduct.map_π_assoc, NatTrans.id_app, Category.id_comp]
  rw [r_π_comp (X := fun a => (W.T a).obj C.obj), r_comp_ι (X := fun a => (W.T a).obj M),
    rank_of_above (C.tri.map (W.T a)) ((C.regular_quot reg).twist a).1, dim_of_heart ((C.regular reg).twist a)]

variable (W) in
def Kept {S : Type*} [Ring S] (u : S →+* End M) (B : W.Good M) : Prop := ∀ t, r ((W.T W.last).map (B.ι ≫ (u t).asHom ≫ B.p)) = 0

theorem r_last (B : W.Good M) : r (W.rows B.ι ≫ W.act M (𝟙 (W.T W.last)) ≫ h) = r ((W.T W.last).map B.ι ≫ biproduct.ι (fun a => (W.T a).obj M) _ ≫ h) := by
  simp only [Twists.rows, act, Category.assoc, biproduct.map_π_assoc, NatTrans.id_app, Category.id_comp]
  exact r_π_comp (X := fun a => (W.T a).obj B.obj) ..

theorem exists_kept (reg : W.Regular M) (t : IsTri f h) (pos : 0 < ρ) (keeps : ∀ s ∈ W.sec W.first W.last, r (f ≫ W.act M s ≫ h) ≤ ρ)
    {S : Type} [Ring S] {u : S →+* End M} {T : Finset S} (span : AddSubgroup.closure (T : Set S) = ⊤) (near : ∀ s, r (f ≫ W.rows (u s).asHom ≫ h) ≤ ρ) :
    ∃ B, Kept W u B ∧ r (f ≫ W.act M (𝟙 (W.T W.first)) ≫ W.rows B.p) ≤ 2 * ρ ∧ r (W.rows B.ι ≫ W.act M (𝟙 (W.T W.last)) ≫ h) ≤ #T * (3 * ρ) := by
  obtain ⟨x, m, B, -, -, a, b⟩ := exists_made_round (𝔽 := ⟨fun _ => True, ⊤, trivial, by simp, by simp, by simp⟩) trivial (fun _ _ => trivial)
    trivial t (C := .whole reg) trivial pos
  have zero : W.rows (Good.whole reg).p = 0 := biproduct.hom_ext _ _ fun _ => (Functor.map_isZero _ (isZero_zero D)).eq_of_tgt ..
  grw [keeps x m] at a b
  rw [zero, comp_zero, comp_zero, RankFn.zero] at a
  obtain ⟨_, _, o⟩ := IsTri.cone (biproduct.desc fun s : T => B.ι ≫ (u s).asHom)
  obtain ⟨C, -, least, -, -, -, last⟩ := W.exists_closure o (.biproduct fun _ => B.below)
  have inside s : B.ι ≫ (u s).asHom ≫ C.p = 0 :=
    (AddSubgroup.closure_le ((Preadditive.leftComp _ B.ι).comp ((Preadditive.rightComp _ C.p).comp u.toAddMonoidHom)).ker).2
      (fun s m => show B.ι ≫ (u s).asHom ≫ C.p = 0 by simpa using biproduct.ι (fun _ : T => B.obj) ⟨s, m⟩ ≫= (least C).1 le_rfl) (span.ge (AddSubgroup.mem_top s))
  refine ⟨C, fun s => ?_, ?_, ?_⟩
  · rw [Functor.map_comp, last, ← Functor.map_comp, show biproduct.desc _ ≫ _ = 0 from biproduct.hom_ext' _ _ fun i => by
      simpa [End.asHom] using inside (s * i)]
    simp
  · have := r_triangle (σ.rankFn 0) (isTri_rows B.tri) (f ≫ W.act M (𝟙 (W.T W.first))) (W.rows C.p)
    rw [← rows_comp, show B.ι ≫ C.p = 0 by simpa [End.asHom] using inside 1, show W.rows 0 = 0 by ext; simp [Twists.rows]] at this
    simp only [Category.assoc, RankFn.zero] at this; linarith
  rw [r_last, last, biproduct.desc_eq, Functor.map_sum, Preadditive.sum_comp]
  refine (RankFn.sum_le ..).trans ((sum_le_sum (g := fun _ => 3 * ρ) fun s _ => ?_).trans (by simp))
  have := r_triangle (σ.rankFn 0) t ((W.T W.last).map B.ι ≫ biproduct.ι (fun a => (W.T a).obj M) _) (W.rows (u s).asHom ≫ h)
  grw [near] at this
  simp only [Twists.rows, Category.assoc, biproduct.ι_map_assoc] at this
  grw [Functor.map_comp_assoc, RankFn.right, Functor.map_comp_assoc, this, ← r_last]; linarith

theorem near_of_rows (reg : W.Regular M) (hl : l ∈ Set.Icc (1 / 4) 4) (low : ∀ C : W.Good M, -γ ≤ W.tilt l C.obj) (t : IsTri f h) (pos : 0 < ρ)
    (keeps : ∀ a b, ∀ s ∈ W.sec a b, r (f ≫ W.act M s ≫ h) ≤ ρ) (first : r (f ≫ W.act M (𝟙 (W.T W.first)) ≫ h) ≤ ρ) {B : W.Good M}
    (u : r (f ≫ W.act M (𝟙 (W.T W.first)) ≫ W.rows B.p) ≤ 2 * ρ) (v : r (W.rows B.ι ≫ W.act M (𝟙 (W.T W.last)) ≫ h) ≤ 2 * ρ) {Z : ℝ}
    (hZ : r (f ≫ W.act M (𝟙 (W.T W.last))) - l * r (f ≫ W.act M (𝟙 (W.T W.first))) + γ + 15 * ρ ≤ Z) :
    W.tilt l B.obj + γ ≤ Z ∧ r (W.rows B.ι ≫ h) + r (f ≫ W.rows B.p) ≤ spread J β size * Z := by
  have t' := isTri_rows (W := W) B.tri
  have a := r_row (σ.rankFn 0) t t' (e := W.act M (𝟙 (W.T W.first))) (by simp [act_act])
  have b := r_row (σ.rankFn 0) t' t (e := W.act M (𝟙 (W.T W.last))) (by simp [act_act])
  rw [(reassoc_of% rows_act B.ι (𝟙 (W.T W.last))) (W.rows B.p), t'.zero, comp_zero, RankFn.zero] at b
  rw [r_rows reg] at a b
  rw [rank_first] at a
  have key : r (f ≫ W.act M (𝟙 (W.T W.last)) ≫ W.rows B.p) + r (W.rows B.ι ≫ W.act M (𝟙 (W.T W.first)) ≫ h) / 4 + (W.tilt l B.obj + γ) + ρ ≤ Z := by
    have p : 0 ≤ l := by linarith [hl.1]
    have := (σ.rankFn 0).nonneg (W.rows B.ι ≫ W.act M (𝟙 (W.T W.first)) ≫ h)
    unfold tilt; linear_combination l * a + l * u + l * first + b + v + hZ + 3 * ρ * hl.2 + hl.1 * r (W.rows B.ι ≫ W.act M (𝟙 (W.T W.first)) ≫ h)
  have p₁ := (σ.rankFn 0).nonneg (W.rows B.ι ≫ W.act M (𝟙 (W.T W.first)) ≫ h)
  have p₂ := (σ.rankFn 0).nonneg (f ≫ W.act M (𝟙 (W.T W.last)) ≫ W.rows B.p)
  have p₃ := low B
  have gap {x y : ℝ} (C : W.Good M) (k : margin β * (x - y) ≤ W.tilt l B.obj - W.tilt l C.obj) : x ≤ y + Z / margin β :=
    sub_le_iff_le_add'.1 ((le_div_iff₀' W.margin_mem.1).2 (by linarith [low C]))
  have gen a : r ((biproduct.π _ a ≫ biproduct.ι _ a) ≫ W.rows B.ι ≫ h) ≤ ∑ _ : Fin (size (margin β)), 4 * Z + Z / margin β := by
    obtain ⟨s, m, H⟩ := W.exists_gen a
    obtain ⟨C, k⟩ := H B
    grw [Category.assoc, RankFn.right]
    refine (gap C (k l hl.2 _)).trans (add_le_add (sum_le_sum fun n _ => ?_) le_rfl)
    have := r_triangle (σ.rankFn 0) t (W.rows B.ι ≫ W.act M (𝟙 (W.T W.first))) (W.act M (s n) ≫ h)
    rw [Category.assoc, act_act_assoc, Category.id_comp, reassoc_of% rows_act, Category.assoc] at this
    refine le_trans ?_ (this.trans (by linarith [keeps _ _ _ (m n)]))
    simp only [act, Category.assoc]; exact (r_π_comp (X := fun a => (W.T a).obj B.obj) ..).ge
  have cogen a : r ((f ≫ W.rows B.p) ≫ biproduct.π _ a ≫ biproduct.ι (fun a => (W.T a).obj B.quot) a) ≤ ∑ _ : Fin (size (margin β)), Z + Z / margin β := by
    obtain ⟨s, m, H⟩ := W.exists_cogen a
    obtain ⟨C, k⟩ := H B
    grw [← Category.assoc, RankFn.left]
    refine (gap C (k l hl.1 _)).trans (add_le_add (sum_le_sum fun n _ => ?_) le_rfl)
    have := r_triangle (σ.rankFn 0) t (f ≫ W.act M (s n)) (W.act M (𝟙 (W.T W.last)) ≫ W.rows B.p)
    rw [Category.assoc, act_act_assoc, Category.comp_id, Category.assoc] at this
    refine le_trans ((r_comp_ι (X := fun a => (W.T a).obj B.quot) ..).ge.trans_eq ?_) (this.trans (by linarith [keeps _ _ _ (m n)]))
    simp only [Category.assoc, ← rows_act]; rfl
  have x := ((σ.rankFn 0).sum_le univ _).trans (sum_le_sum fun a _ => gen a)
  have y := ((σ.rankFn 0).sum_le univ _).trans (sum_le_sum fun a _ => cogen a)
  rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp] at x
  rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id] at y
  refine ⟨by linarith, (add_le_add x y).trans_eq ?_⟩
  simp only [spread, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end FormsAsCovers.Labels.True
