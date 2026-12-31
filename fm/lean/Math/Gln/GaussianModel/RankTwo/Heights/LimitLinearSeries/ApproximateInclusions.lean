import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.FinitePrecisionModules
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.SmithForm
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {α : Type*} {ι κ : Type} [Finite ι] [Finite κ] {W X Y Z : K.Mod ι} {A B : K.Sub ι} {d d' e e' θ t : ℝ}

structure Nearly (d e : ℝ) (Y Z : K.Mod ι) : Prop where
  depth : 0 ≤ d
  out : ∃ V, rk V ≤ e ∧ twist d Y ≤ Z ⊔ sub V

theorem exists_relImage_sub (R : K.Mod (ι ⊕ κ)) (V : K.Sub ι) : ∃ C, rk C ≤ rk V ∧ R.relImage (sub V) ≤ R.relImage ⊥ ⊔ sub C := by
  obtain ⟨C, c, h⟩ := exists_summand R (ker .fst)
  refine ⟨C.relImage V, ?_, fun y m => ?_⟩
  · have : C.comap .inr = ⊥ := by
      rw [← relImage_bot, eq_bot_iff]; intro y m
      obtain ⟨x, z, m⟩ := mem_relImage.1 m
      have : Sum.elim x y ∈ (⊥ : K.Sub _) := c.disjoint.le_bot ⟨by simpa [Pi.zero_def] using z, m⟩
      simpa [funext_iff] using fun k => congrFun (mem_bot.1 this) (.inr k)
    rw [rk_relImage, this, rk_bot]; linarith [rk_mono (inf_le_left (a := V) (b := C.map .fst)), rk_nonneg (V ⊓ C.comap .inl)]
  obtain ⟨x, v, r⟩ := mem_relImage.1 m
  obtain ⟨a, ⟨a₁, a₂⟩, b, ⟨-, b₂⟩, s⟩ := mem_sup.1 (h.ge r)
  have z : (fun i => a (.inl i)) = 0 := by simpa using a₂
  refine mem_sup.2 ⟨fun k => a (.inr k), mem_relImage.2 ⟨_, mem_bot.2 z, mem_iff_rel.1 a₁⟩, fun k => b (.inr k), ?_, funext fun k => congrFun s (.inr k)⟩
  rw [Hom.map_relImage]
  refine mem_relImage.2 ⟨_, ?_, mem_iff_rel.1 b₂⟩
  convert v; rename_i i; simpa [show a (.inl i) = 0 from congrFun z i] using congrFun s (.inl i)

theorem relImage_sup_prod {L : Lin} (R : L.Sub (ι ⊕ κ)) (X Z : L.Sub ι) (Y : L.Sub κ) : (R ⊔ Z.prod Y).relImage X = R.relImage (X ⊔ Z) ⊔ Y := by
  ext y
  constructor
  · intro m
    obtain ⟨x, v, r⟩ := mem_relImage.1 m
    obtain ⟨a, a₁, b, b₁, s⟩ := mem_sup.1 r
    have ⟨b₁, b₂⟩ := rel_prod.1 (mem_iff_rel.1 b₁)
    refine mem_sup.2 ⟨_, mem_relImage.2 ⟨_, mem_sup.2 ⟨x, v, _, neg_mem b₁, funext fun i => ?_⟩, mem_iff_rel.1 a₁⟩, _, b₂, funext fun k => congrFun s (.inr k)⟩
    simp [← show a (.inl i) + b (.inl i) = x i from congrFun s (.inl i)]
  · intro m
    obtain ⟨a, a₁, b, b₁, rfl⟩ := mem_sup.1 m
    obtain ⟨_, v, r⟩ := mem_relImage.1 a₁
    obtain ⟨x, x₁, z, z₁, rfl⟩ := mem_sup.1 v
    exact mem_relImage.2 ⟨x, x₁, mem_sup.2 ⟨_, r, _, rel_prod.2 ⟨neg_mem z₁, b₁⟩, by ext (i | i) <;> simp⟩⟩

theorem relSymm_sup_prod {L : Lin} (R : L.Sub (ι ⊕ κ)) (Z : L.Sub ι) (Y : L.Sub κ) : (R ⊔ Z.prod Y).relSymm = R.relSymm ⊔ Y.prod Z := by
  have h {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ)) (Z : L.Sub ι) (Y) : R.relSymm ⊔ Y.prod Z ≤ (R ⊔ Z.prod Y).relSymm :=
    sup_le (rel_le_iff.2 fun _ _ m => rel_relSymm.2 (le_sup_left (a := R) (rel_relSymm.1 m)))
      (rel_le_iff.2 fun _ _ m => rel_relSymm.2 (le_sup_right (a := R) (rel_prod.2 (rel_prod.1 m).symm)))
  refine le_antisymm (rel_le_iff.2 fun _ _ m => rel_relSymm.1 (h R.relSymm Y Z ?_)) (h ..)
  rw [relSymm_relSymm]; exact rel_relSymm.1 m

theorem relPreimage_sup_prod {L : Lin} (R : L.Sub (ι ⊕ κ)) (Z : L.Sub ι) (X Y : L.Sub κ) : (R ⊔ Z.prod Y).relPreimage X = R.relPreimage (X ⊔ Y) ⊔ Z := by
  rw [← relImage_relSymm, relSymm_sup_prod, relImage_sup_prod, relImage_relSymm]

theorem relImage_relPreimage_le {L : Lin} (R : L.Sub (ι ⊕ κ)) (Y : L.Sub κ) : R.relImage (R.relPreimage Y) ≤ Y ⊔ R.relImage ⊥ := fun y m => by
  obtain ⟨x, m, r⟩ := mem_relImage.1 m
  obtain ⟨z, m, s⟩ := mem_relPreimage.1 m
  exact mem_sup.2 ⟨z, m, y - z, mem_relImage.2 ⟨_, by simp, r.sub s⟩, by simp⟩

theorem relPreimage_relImage_le {L : Lin} (R : L.Sub (ι ⊕ κ)) (Y : L.Sub ι) : R.relPreimage (R.relImage Y) ≤ Y ⊔ R.relPreimage ⊥ := by
  simpa using relImage_relPreimage_le R.relSymm Y

theorem inf_relPreimage_le {L : Lin} (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) (Y) : X ⊓ R.relPreimage Y ≤ R.relPreimage (R.relImage X ⊓ Y) := fun x ⟨m, h⟩ =>
  let ⟨y, n, r⟩ := mem_relPreimage.1 h; mem_relPreimage.2 ⟨y, ⟨mem_relImage.2 ⟨x, m, r⟩, n⟩, r⟩

theorem inf_relImage_le {L : Lin} (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) (Y) : Y ⊓ R.relImage X ≤ R.relImage (R.relPreimage Y ⊓ X) := by
  simpa using inf_relPreimage_le R.relSymm Y X

namespace Nearly

theorem of_twist (h : 0 ≤ d) (l : twist d Y ≤ Z) : Nearly d 0 Y Z := ⟨h, ⊥, by simp, le_sup_of_le_left l⟩
theorem of_le (l : Y ≤ Z) : Nearly 0 0 Y Z := of_twist le_rfl (by rwa [twist_zero])
protected theorem refl (Y : K.Mod ι) : Nearly 0 0 Y Y := of_le le_rfl
theorem nonneg (h : Nearly d e Y Z) : 0 ≤ e := let ⟨V, r, _⟩ := h.out; (rk_nonneg V).trans r

protected theorem mono (h : Nearly d e Y Z) (a : d ≤ d' := by linarith) (b : e ≤ e' := by linarith) : Nearly d' e' Y Z :=
  ⟨h.depth.trans a, h.out.imp fun _ h => ⟨h.1.trans b, (twist_le_twist a le_rfl).trans h.2⟩⟩

protected theorem trans (h : Nearly d e X Y) (k : Nearly d' e' Y Z) : Nearly (d + d') (e + e') X Z := by
  obtain ⟨⟨p, V, r, l⟩, q, U, s, m⟩ := And.intro h k
  refine ⟨add_nonneg p q, U ⊔ V, by linarith [rk_sup_le U V], ?_⟩
  rw [add_comm, ← twist_twist]
  grw [l, Hom.map_sup, m]; simp [sup_assoc]

theorem trans_le (h : Nearly d e X Y) (l : Y ≤ Z) : Nearly d e X Z := (h.trans (of_le l)).mono
theorem of_le_left (h : Nearly d e Y Z) (l : X ≤ Y) : Nearly d e X Z := ((of_le l).trans h).mono

protected theorem twist (h : Nearly d e Y Z) (t) : Nearly d e (twist t Y) (twist t Z) :=
  ⟨h.depth, h.out.imp fun _ h => ⟨h.1, by rw [twist_comm]; grw [h.2]; simp⟩⟩

theorem twist_left (h : Nearly d e Y Z) : Nearly 0 e (twist d Y) Z := ⟨le_rfl, by rw [twist_zero]; exact h.out⟩
theorem of_twist_left (h : Nearly 0 e (twist d Y) Z) (p : 0 ≤ d) : Nearly d e Y Z := ((of_twist p le_rfl).trans h).mono

protected theorem relImage (h : Nearly d e Y Z) (R : K.Mod (ι ⊕ κ)) : Nearly d e (R.relImage Y) (R.relImage Z) := by
  obtain ⟨p, V, r, l⟩ := h
  obtain ⟨C, c, h⟩ := exists_relImage_sub (R ⊔ Z.prod ⊥) V
  simp only [relImage_sup_prod, sup_bot_eq, bot_sup_eq] at h
  exact ⟨p, C, c.trans r, le_trans (by rw [Hom.map_relImage, sup_comm]; exact relImage_mono (twist_le _ p) l) h⟩

protected theorem relPreimage (h : Nearly d e Y Z) (R : K.Mod (κ ⊕ ι)) : Nearly d e (R.relPreimage Y) (R.relPreimage Z) := by
  simpa using h.relImage R.relSymm

protected theorem map (h : Nearly d e Y Z) (f : Mat ι κ) : Nearly d e (Y.map f) (Z.map f) := by simpa using h.relImage (relOfMat f)
protected theorem comap (h : Nearly d e Y Z) (f : Mat κ ι) : Nearly d e (Y.comap f) (Z.comap f) := by simpa using h.relPreimage (relOfMat f)

theorem inf_right (h : Nearly d e Y Z) (W) : Nearly d e (Y ⊓ W) (Z ⊓ W) := by
  have (Y : K.Mod ι) : (relOfMat 1 ⊓ W.comap .fst).relImage Y = Y ⊓ W := by ext; simp
  simpa only [this] using h.relImage (relOfMat (1 : Mat ι ι) ⊓ W.comap .fst)

theorem inf_left (h : Nearly d e Y Z) (W) : Nearly d e (W ⊓ Y) (W ⊓ Z) := by simpa only [inf_comm] using h.inf_right W
theorem inf_self (h : Nearly d e Y Z) : Nearly d e Y (Y ⊓ Z) := by simpa using h.inf_left Y
theorem inf_inf (h : Nearly d e W X) (k : Nearly d' e' Y Z) : Nearly (d + d') (e + e') (W ⊓ Y) (X ⊓ Z) := (h.inf_right Y).trans (k.inf_left X)
protected theorem inf (h : Nearly d e X Y) (k : Nearly d' e' X Z) : Nearly (d + d') (e + e') X (Y ⊓ Z) := by simpa using h.inf_inf k

theorem sup_right (h : Nearly d e Y Z) (W) : Nearly d e (Y ⊔ W) (Z ⊔ W) :=
  ⟨h.depth, h.out.imp fun _ k => ⟨k.1, by rw [Hom.map_sup, sup_right_comm]; exact sup_le_sup k.2 (twist_le _ h.depth)⟩⟩

theorem sup_left (h : Nearly d e Y Z) (W) : Nearly d e (W ⊔ Y) (W ⊔ Z) := by simpa only [sup_comm] using h.sup_right W
theorem sup_self (h : Nearly d e Y Z) : Nearly d e (Z ⊔ Y) Z := by simpa using h.sup_left Z
theorem sup_sup (h : Nearly d e W X) (k : Nearly d' e' Y Z) : Nearly (d + d') (e + e') (W ⊔ Y) (X ⊔ Z) := (h.sup_right Y).trans (k.sup_left X)
protected theorem sup (h : Nearly d e X Z) (k : Nearly d' e' Y Z) : Nearly (d + d') (e + e') (X ⊔ Y) Z := by simpa using h.sup_sup k

protected theorem left (h : Nearly d e Y Z) (κ : Type) [Finite κ] : Nearly d (Nat.card κ * e) (Y.left κ) (Z.left κ) := by
  obtain ⟨p, V, r, l⟩ := h
  refine ⟨p, V.left κ, by rw [rk_left]; gcongr, ?_⟩
  rw [Lax.map_left, Lax.map_left, ← left_sup]; exact fun x m => mem_left.2 fun k => l (mem_left.1 m k)

protected theorem move (h : Nearly d e Y Z) (g) : Nearly d e (move g Y) (move g Z) :=
  let ⟨p, V, r, l⟩ := h; ⟨p, perm g V, by simpa, by simpa using (move g).mono l⟩

theorem nearly_zero_excess (A B : K.Sub ι) : Nearly 0 (exc A B) (sub A) (sub B) := by
  obtain ⟨C, -, -, -, s, r⟩ := rich_top.exists_compl_in (X := B) (N := A) auxiliaryOperator_top trivial
  refine ⟨le_rfl, C, r.le, ?_⟩
  rw [twist_zero, ← Hom.map_sup, sub_le_sub_iff_le]; exact s.ge.trans (sup_le_sup_right inf_le_left _)

theorem rankModulo_core_le_of_nearly (h : Nearly d e Y Z) : exc (core Y) (core Z) ≤ e := by
  obtain ⟨V, r, l⟩ := h.out
  have : core Y ≤ core Z ⊔ V := by simpa using core.mono l
  rw [exc]; linarith [rk_mono (sup_le this le_sup_left), rk_sup_le (core Z) V]

theorem excess_span_le (h : Nearly d e Y Z) : exc (span Y) (span Z) ≤ e := by
  obtain ⟨V, r, l⟩ := h.out
  have : span Y ≤ span Z ⊔ V := by simpa using span.mono l
  rw [exc]; linarith [rk_mono (sup_le this le_sup_left), rk_sup_le (span Z) V]

theorem divisible (h : Nearly d e (sub A) Z) (t) : Nearly 0 e (sub A) (twist t Z) := by simpa using (h.twist t).twist_left

theorem gens_le (h : Nearly d e Y Z) : gens (twist d Y) Z ≤ e := by
  obtain ⟨V, r, l⟩ := h.out
  have : twist d Y ⊔ Z = (twist d Y ⊔ Z) ⊓ sub V ⊔ Z := by rw [inf_sup_assoc_of_le _ le_sup_right, inf_of_le_left (sup_le (l.trans (sup_comm ..).le) le_sup_right)]
  rw [← gens_sup, this, gens_sup]
  exact (gens_le_rk ..).trans ((rk_mono (span_le_iff.2 inf_le_right)).trans r)

theorem of_gens (Y Z : K.Mod ι) : Nearly 0 (gens Y Z) Y (Z ⊔ sub (core Y)) := by
  obtain ⟨R, r⟩ := exists_image Y
  obtain ⟨X, -, l, x⟩ := exists_generators (lat (R.map .fst)) ((sub R).relPreimage Z)
  have g := gens_relImage r Z 0
  rw [gens_lat, inf_of_le_left (by rw [Hom.map_map, ← relPreimage_top]; gcongr; exact le_top)] at x
  rw [twist_zero, lead_zero, ← x] at g
  have : Nearly 0 (gens Y Z) (lat (R.map .fst)) ((sub R).relPreimage Z) := ⟨le_rfl, span X, g.ge, by rw [twist_zero]; grw [← le_sub_span]; exact l⟩
  have := (this.relImage (sub R)).trans_le (relImage_relPreimage_le ..)
  rw [relImage_lat_source, r] at this
  exact this.trans_le (by simp [← r])

theorem of_len_sup (p : 0 < d) (w : core Y ≤ core Z) (h : len Y (Z ⊔ twist d Y) ≤ d * e) : Nearly d e Y Z :=
  (((of_gens (twist d Y) Z).trans_le (sup_le le_rfl (le_core_iff.1 (by simpa)))).of_twist_left p.le).mono le_rfl
    (le_of_mul_le_mul_left ((le_len_sup_twist Y Z p.le).trans h) p)

theorem of_len (p : 0 < d) (h : len Y Z ≤ d * e) (w : Y ≲ Z := by within) : Nearly d e Y Z :=
  of_len_sup p w.core_le ((len_mono_right Y le_sup_left).trans h)

theorem of_socle (p : 0 < d) (h : len (Y ⊓ twist (-d) Z) Z ≤ d * e) (w : Y ≲ Z := by within) : Nearly d e Y Z :=
  of_len_sup p w.core_le ((len_sup_twist_eq_ker Y Z p.le).trans_le h)

theorem lenLe {r} (h : Nearly d e Y Z) (l : Y ≤ X) (k : twist θ X ≤ Z) (g : gens X Z ≤ r) (p : 0 ≤ θ := by positivity) : LenLe (d * r + θ * e) Y Z := by
  have w : X ≲ Z := ⟨θ, k⟩
  have a := len_sup_twist_le Y Z h.depth
  have b := len_le_mul_gens (Y := twist d Y) p (((twist θ).mono ((twist_le _ h.depth).trans l)).trans k)
  refine ⟨by within, ?_⟩
  rw [len_eq_of_le_left (twist_le Y h.depth) Z, sup_comm]
  linarith [mul_le_mul_of_nonneg_left h.gens_le p, mul_le_mul_of_nonneg_left ((gens_mono l (le_refl Z)).trans g) h.depth]

theorem nearly_inf_pow {S : Set Site} {U : K.Sub Unit} (h : Nearly d e Y Z) (y : Lies S Y) (z : Lies S Z) (u : On Sᶜ U) :
    Nearly d (rk U * e) (Y ⊓ (sub U).pow ι) (Z ⊓ (sub U).pow ι) := by
  obtain ⟨p, V, r, l⟩ := h
  obtain ⟨T, i, c, o⟩ := Lies.exists_countable ((Lies S).prod y z)
  obtain ⟨Q, i', c', u⟩ := On.exists_countable u
  obtain ⟨g, R, f, -, -, q, v⟩ := exists_perm_fresh c c' V
  have ⟨y', z'⟩ := Lies.summands o
  replace l : twist d Y ≤ Z ⊔ sub (perm g V) := by simpa [Lies.fixed y' f, Lies.fixed z' f] using (move g).mono l
  have r : rk (perm g V) ≤ e := by simpa
  generalize perm g V = V' at v l r
  refine ⟨p, V' ⊓ U.pow ι, by rw [rk_inf_pow (by sites), mul_comm]; gcongr; exact rk_nonneg U, ?_⟩
  have := smul_le_right (I := lat U) l
  rw [smul_sup_eq, smul_twist, lat_smul, lat_smul, lat_smul] at this
  simpa using this

end Nearly

namespace LenLe

theorem of_le (l : Y ≤ Z) : LenLe 0 Y Z := ⟨l.within, (len_of_le l).le⟩
theorem nonneg (h : LenLe e Y Z) : 0 ≤ e := (len_nonneg ..).trans h.le
protected theorem mono (h : LenLe e Y Z) (l : e ≤ e' := by linarith) : LenLe e' Y Z := ⟨h.1, h.2.trans l⟩

protected theorem trans (h : LenLe e X Y) (k : LenLe e' Y Z) : LenLe (e + e') X Z :=
  ⟨h.1.trans k.1, (len_triangle X Y Z h.1 k.1).trans (add_le_add h.2 k.2)⟩

theorem trans_le (h : LenLe e X Y) (l : Y ≤ Z) : LenLe e X Z := (h.trans (of_le l)).mono
theorem of_le_left (h : LenLe e Y Z) (l : X ≤ Y) : LenLe e X Z := ((of_le l).trans h).mono

protected theorem relImage (h : LenLe e Y Z) (R : K.Mod (ι ⊕ κ)) : LenLe e (R.relImage Y) (R.relImage Z) :=
  ⟨.relImage .rfl h.1, (len_relImage_le R Y Z h.1).trans h.2⟩

protected theorem relPreimage (h : LenLe e Y Z) (R : K.Mod (κ ⊕ ι)) : LenLe e (R.relPreimage Y) (R.relPreimage Z) := by simpa using h.relImage R.relSymm
theorem inf_right (h : LenLe e Y Z) (W) : LenLe e (Y ⊓ W) (Z ⊓ W) := ⟨h.1.inf_inf .rfl, (len_inf_right Y Z W h.1).trans h.2⟩
theorem inf_left (h : LenLe e Y Z) (W) : LenLe e (W ⊓ Y) (W ⊓ Z) := by simpa only [inf_comm] using h.inf_right W
theorem inf_self (h : LenLe e Y Z) : LenLe e Y (Y ⊓ Z) := by simpa using h.inf_left Y
theorem sup_right (h : LenLe e Y Z) (W) : LenLe e (Y ⊔ W) (Z ⊔ W) := ⟨h.1.sup_sup .rfl, (len_sup_right Y Z W h.1).trans h.2⟩
theorem sup_left (h : LenLe e Y Z) (W) : LenLe e (W ⊔ Y) (W ⊔ Z) := by simpa only [sup_comm] using h.sup_right W
theorem sup_sup (h : LenLe e W X) (k : LenLe e' Y Z) : LenLe (e + e') (W ⊔ Y) (X ⊔ Z) := (h.sup_right Y).trans (k.sup_left X)
protected theorem sup (h : LenLe e X Z) (k : LenLe e' Y Z) : LenLe (e + e') (X ⊔ Y) Z := by simpa using h.sup_sup k
protected theorem move (h : LenLe e Y Z) (g) : LenLe e (move g Y) (move g Z) := ⟨h.1.move g, (len_move ..).trans_le h.2⟩
protected theorem twist (h : LenLe e Y Z) (t) : LenLe e (twist t Y) (twist t Z) := ⟨by simpa using h.1, (len_twist t Y Z h.1).trans_le h.2⟩

protected theorem left (h : LenLe e Y Z) (κ : Type) [Finite κ] : LenLe (Nat.card κ * e) (Y.left κ) (Z.left κ) :=
  ⟨h.1.left, by rw [len_left Y Z h.1]; grw [h.2]⟩

theorem finsetSup {Y Z : α → K.Mod ι} (s : Finset α) (h : ∀ a, LenLe e (Y a) (Z a)) : LenLe (s.card * e) (s.sup Y) (s.sup Z) := by
  induction s using Finset.cons_induction with
  | empty => simpa using of_le le_rfl
  | cons a s _ k => rw [Finset.sup_cons, Finset.sup_cons]; exact ((h a).sup_sup k).mono (by simp; linarith)

theorem lenLe_inf_pow {S : Set Site} {U : K.Sub Unit} (h : LenLe e Y Z) (y : Lies S Y) (z : Lies S Z) (u : On Sᶜ U) :
    LenLe (rk U * e) (Y ⊓ (sub U).pow ι) (Z ⊓ (sub U).pow ι) :=
  ⟨h.1.inf_inf .rfl, by rw [← lat_smul, ← lat_smul, len_smul_right _ _ _ h.1, fibreRank_lat]; exact mul_le_mul_of_nonneg_left h.2 (rk_nonneg U)⟩

end LenLe
end RankTwoForms.Heights
