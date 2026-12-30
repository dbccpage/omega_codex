import Gln.GaussianModel.RankTwo.Points.Values.Basic
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Finite κ] {Y Z : K.Mod ι} {t : ℝ} {γ : Weight P} {A B : P → K.Sub ι}

def Rigid (γ : Weight P) (B : P → K.Sub ι) : Prop := ∀ ⦃Y Z⦄, Y ≲ Z → ∃ c, Tendsto (fun z => len Y (Z ⊔ sub (B z))) γ.ae (𝓝 c)

namespace Skew

theorem len_le_add_gens (p : 0 ≤ t) (l : twist t Y ≤ Z) (V V' : K.Mod ι) (v : V ≲ V' ⊔ ball 0 := by within) :
    len Y (Z ⊔ V') ≤ len Y (Z ⊔ V) + t * gens V V' := by
  have w : Y ≲ Z := ⟨t, l⟩
  rw [len_eq_of_le_right Y (le_sup_right : Z ⊔ V' ≤ V ⊔ (Z ⊔ V'))]
  refine add_le_add (len_mono_right _ (by order)) ((len_le_mul_gens p (le_sup_of_le_left (le_trans (by gcongr; simp) l))).trans ?_)
  refine mul_le_mul_of_nonneg_left ((gens_mono inf_le_right le_rfl).trans ?_) p
  rw [gens_sup]; exact gens_anti _ le_sup_right

theorem len_le_add_excess (p : 0 ≤ t) (l : twist t Y ≤ Z) (A B : K.Sub ι) : len Y (Z ⊔ sub B) ≤ len Y (Z ⊔ sub A) + t * exc A B := by
  have w : Y ≲ Z := ⟨t, l⟩
  obtain ⟨C, -, -, -, e, r⟩ := rich_top.exists_compl_in (X := B) (N := A) auxiliaryOperator_top trivial
  have : sub A ≤ sub B ⊔ sub C := by rw [← Hom.map_sup, sub_le_sub_iff_le]; order
  rw [len_eq_of_le_right Y (le_sup_left : Z ⊔ sub B ≤ _ ⊔ sub C)]
  refine add_le_add (len_mono_right _ (by order)) ?_
  calc _ ≤ len (Z ⊔ sub B ⊔ sub C ⊓ (Y ⊔ (Z ⊔ sub B))) (Z ⊔ sub B) := len_mono_left (by rw [← sup_inf_assoc_of_le _ le_sup_right]; order) _
    _ ≤ t * rk (span (sub C ⊓ (Y ⊔ (Z ⊔ sub B)))) := by
      rw [len_sup']; refine len_le_mul_rk p ?_
      have := twist_le Z p
      simp only [Hom.map_inf, Hom.map_sup, twist_sub]; order
    _ ≤ _ := by rw [← r]; gcongr; exact span_le_iff.2 inf_le_left

theorem bdd_len (w : Y ≲ Z) (V : P → K.Mod ι) : Bdd fun z => len Y (Z ⊔ V z) := .of_mem fun _ => ⟨len_nonneg .., len_mono_right _ le_sup_left⟩

theorem len_sup_pow {S} {D : K.Sub Unit} (d : On Sᶜ D) (y : Lies S Y) (z : Lies S Z) (w : Y ≲ Z) : len Y (Z ⊔ sub (D.pow ι)) = (1 - rk D) * len Y Z := by
  have e := len_smul_right (lat D) (Y ⊔ Z) Z
  have s := len_split ((sub D).pow ι) (le_sup_right : Z ≤ Y ⊔ Z)
  rw [lat_smul, lat_smul, len_inf_of_le inf_le_right, fibreRank_lat, len_sup] at e
  rw [e, len_sup_of_le le_sup_left, len_sup] at s
  rw [Lax.map_pow]; linarith

theorem len_sup_relPreimage (R : K.Mod (ι ⊕ κ)) (l : Z ≤ Y) (w : Y ≲ Z) (B) :
    len Y (Z ⊔ R.relPreimage B) = len Y (Z ⊔ R.relPreimage ⊤) + len (R.relImage Y) (R.relImage Z ⊔ B) := by
  have e : Y ⊓ R.relPreimage ⊤ = (Y.comap .fst ⊓ R).map .fst := by ext; rw [mem_map_fst]; simp
  have v : R.relImage Y ≲ R.relImage Z ⊔ B := by within
  rw [len_eq_of_le_right Y (show Z ⊔ R.relPreimage B ≤ Z ⊔ R.relPreimage ⊤ by gcongr; simp), inf_comm, sup_inf_assoc_of_le _ l, sup_comm Z (_ ⊓ _),
    len_sup_of_le le_sup_left, inf_comm, e, len_map _ _ _ (by rw [← e]; within), add_right_inj]
  refine (len_congr_right (rel_ext fun x y => ?_)).trans (len_map _ _ _ v).symm
  simp only [rel_inf, rel_comap_fst, rel_comap_snd, Lin.Sub.mem_sup, mem_relImage, mem_relPreimage]
  refine and_congr_right fun ⟨_, r⟩ => ⟨?_, ?_⟩
  · rintro ⟨a, m, b, ⟨c, n, s⟩, rfl⟩; exact ⟨y - c, ⟨a, m, by simpa using r.sub s⟩, c, n, by simp⟩
  · rintro ⟨b, ⟨a, m, s⟩, c, n, rfl⟩; exact ⟨a, m, x - a, ⟨c, n, by simpa using r.sub s⟩, by simp⟩

theorem gens_le_loss {W : K.Mod ι} {X : K.Sub κ} {φ : Mat κ ι} (l : (lat X).map φ ≤ W) (p : 0 < t) :
    gens (twist t (lat (X.map φ))) W ≤ rk (X.map φ) - test t φ X := by
  refine (gens_anti _ l).trans ?_
  rw [← gens_twist (-t), twist_twist, neg_add_cancel, twist_zero, gens_lat, inf_of_le_left (twist_le_sub.2 ((lat_map_le ..).trans (lat_le_sub _)))]
  exact sub_le_sub_left ((test_eq_rkMod ..).trans_le (rkMod_le_rk_lead _)) _

theorem const_of_near [γ.IsMean] {u : P → ℝ} (b : Bdd u)
    (h : ∀ ε > 0, ∃ v e : P → ℝ, (∃ c, Tendsto v γ.ae (𝓝 c)) ∧ Bdd e ∧ γ e ≤ ε ∧ ∀ z, |u z - v z| ≤ e z) : ∃ c, Tendsto u γ.ae (𝓝 c) := by
  refine ⟨γ u, (tendsto_ae_iff b).2 <| le_antisymm (le_of_forall_pos_le_add fun ε p => ?_) (γ.nonneg fun _ => abs_nonneg _)⟩
  obtain ⟨v, e, ⟨c, t⟩, d, l, h⟩ := h _ (half_pos p)
  have k : (γ fun z => |u z - c|) ≤ γ e := γ.le_of_forall_pos fun η p => (Metric.tendsto_nhds.1 t η p).mono fun z d =>
    (abs_sub_le ..).trans (add_le_add (h z) d.le)
  have a := γ.abs_le (f := fun z => u z - c)
  have m := γ.mono fun z => abs_sub_le (u z) c (γ u)
  simp [abs_sub_comm c] at a m; linarith

theorem const_of_loss [γ.IsMean] {u : P → ℝ} {v : ℝ → P → ℝ} (b : Bdd u) (a : Lossless γ A) (φ : Mat ι κ) (c : ∀ s, ∃ c, Tendsto (v s) γ.ae (𝓝 c))
    (h : ∀ s > 0, ∀ z, |u z - v s z| ≤ t * (rk ((A z).map φ) - test s φ (A z))) : ∃ c, Tendsto u γ.ae (𝓝 c) := const_of_near b fun ε e => by
  obtain ⟨s, p, l⟩ := ((eventually_gt_atTop 0).and (((a.test φ).const_mul t).eventually_le_const (by simpa using e))).exists
  have : Bdd fun z => test s φ (A z) := by simp only [test_eq_rk _ _ p]; fun_prop
  exact ⟨_, _, c s, by fun_prop, by rwa [γ.const_mul], h s p⟩

end Skew
open Skew

namespace Rigid

theorem relPreimage (h : Rigid γ B) (R : K.Sub (κ ⊕ ι)) : Rigid γ fun z => R.relPreimage (B z) := fun Y Z w => by
  have v : Y ⊔ Z ≲ Z := by within
  obtain ⟨c, t⟩ := h (Within.rfl.relImage (R := sub R) v)
  exact ⟨_, (t.const_add _).congr fun z => by rw [← len_sup_relPreimage _ le_sup_right v, len_sup_of_le le_sup_left, Hom.map_relPreimage]⟩

theorem copy (h : Rigid γ B) (g) : Rigid γ fun z => perm g (B z) := fun Y Z w =>
  (h (w.move g⁻¹)).imp fun _ t => t.congr fun z => by rw [← len_move g]; simp

theorem of_sup {T : Set Site} {D : K.Sub Unit} (h : Rigid γ fun z => B z ⊔ D.pow ι) (c : T.Countable) (b : ∀ z, On T (B z)) (d : On Tᶜ D) (n : rk D < 1) :
    Rigid γ B := fun Y Z w => by
  obtain ⟨U, u, i, y⟩ := exists_lies_union T (Y.prod Z)
  obtain ⟨V, s, v, o⟩ := On.exists_countable d
  obtain ⟨g, f, j⟩ := exists_perm_disjoint c v u i.symm
  have d : On (T ∪ U)ᶜ (perm g D) := On.compl (On.image o g) <| Set.disjoint_union_left.2 ⟨Set.disjoint_right.2 <| by
    rintro _ ⟨x, m, rfl⟩ t; exact s m (g.injective (f _ t) ▸ t), j⟩
  obtain ⟨a, t⟩ := h.copy g w
  refine ⟨_, (t.div_const (1 - rk D)).congr fun z => ?_⟩
  have := b z
  simp only [Hom.map_sup, On.fixed (b z) f]
  rw [← sup_assoc, Lax.map_pow (perm g).toLax, len_sup_pow d (by sites) (by sites) (by within), (perm g).rk_eq, mul_div_cancel_left₀ _ (sub_pos.2 n).ne']

variable [γ.IsMean]

theorem of_near (h : ∀ ε > 0, ∃ A, Rigid γ A ∧ ∀ᶠ z in γ.ae, dist (B z) (A z) < ε) : Rigid γ B := fun Y Z w => const_of_near (bdd_len w _) fun ε e => by
  obtain ⟨t, p, l⟩ := w.exists_pos
  obtain ⟨A, a, d⟩ := h _ (div_pos e p)
  refine ⟨_, fun z => t * dist (B z) (A z), a w, by fun_prop, by simpa using γ.mono_ae (d.mono fun z d => (le_div_iff₀' p).1 d.le), fun z => ?_⟩
  simp only [abs_sub_le_iff, sub_le_iff_le_add']
  exact ⟨by grw [dist_comm, ← excess_le_dist₂]; exact len_le_add_excess p.le l .., by grw [← excess_le_dist₂]; exact len_le_add_excess p.le l ..⟩

theorem of_lattices (a : Lossless γ A) (h : ∀ k ≥ 0, ∀ Y ≤ ball 0, ball k ≤ Y → ∃ c, Tendsto (fun z => len Y (ball k ⊔ sub (A z))) γ.ae (𝓝 c)) : Rigid γ A := by
  have one {Y Z : K.Mod ι} (y : Y ⊔ Z ≲ ball 0) (z : ball 0 ≲ Z) : ∃ c, Tendsto (fun z => len Y (Z ⊔ sub (A z))) γ.ae (𝓝 c) := by
    obtain ⟨s, y⟩ := y
    obtain ⟨k, p, z⟩ := (z.trans (within_twist s Z)).exists_pos
    rw [twist_ball, add_zero] at z
    have l : twist s Z ≤ twist s (Y ⊔ Z) := by gcongr; simp
    obtain ⟨⟨_, u⟩, _, v⟩ := And.intro (h k p.le _ y (z.trans l)) (h k p.le _ (l.trans y) z)
    refine ⟨_, (u.sub v).congr fun x => ?_⟩
    rw [len_eq_of_le_left l _, add_sub_cancel_right, ← sup_assoc, sup_of_le_left z, ← len_sup_of_le (Y := Y) le_sup_left, ← len_twist s (Y ⊔ Z) _]
    simp
  have two {Y Z : K.Mod ι} (w : Y ≲ Z) (b : Z ≲ ball 0) : ∃ c, Tendsto (fun z => len Y (Z ⊔ sub (A z))) γ.ae (𝓝 c) := by
    obtain ⟨t, p, l⟩ := w.exists_pos
    obtain ⟨R, e⟩ := exists_image Z
    refine const_of_loss (t := t) (A := fun z => R.prod (A z)) (bdd_len w _) ?_ (Mat.snd.copair 1)
      (fun s => one (Y := Y) (Z := Z ⊔ ball s) (by within) (by within)) fun s q z => ?_
    · simpa only [inf_comm, Lin.Sub.prod] using (a.comap .snd).inf (R.comap .fst)
    have i : Z ⊔ sub (A z) ≤ sub ((R.prod (A z)).map (Mat.snd.copair 1)) := by
      rw [← span_le_iff, map_copair_prod, ← e]; simp [relImage_top]
    have j : (lat (R.prod (A z))).map (Mat.snd.copair 1) ≤ Z ⊔ sub (A z) := by
      rw [lat_prod, map_copair_prod, Lin.Sub.map_one, ← e, Lin.Sub.relImage, lat]; gcongr ?_ ⊔ ?_
      exacts [Lin.Sub.map_mono _ (le_inf (inf_le_right.trans (ball_le_comap ..)) inf_le_left), lat_le_sub _]
    have k := len_le_add_gens p.le (le_sup_of_le_left l : _ ≤ Z ⊔ sub (A z)) (twist s (lat ((R.prod (A z)).map (Mat.snd.copair 1)))) (Z ⊔ sub (A z))
    grw [gens_le_loss j q] at k
    rw [sup_idem, twist_lat, inf_comm, ← sup_inf_assoc_of_le _ i, len_inf_of_le (within_sub_iff.1 (by within))] at k
    rw [abs_of_nonneg (sub_nonneg.2 (len_mono_right _ (by order))), sup_right_comm]; linarith
  intro Y Z w
  wlog l : Z ≤ Y generalizing Y
  · simpa only [fun V => len_sup_of_le (Y := Y) (le_sup_left : Z ≤ Z ⊔ V)] using this (Y := Y ⊔ Z) (by within) le_sup_right
  obtain ⟨t, p, k⟩ := w.exists_pos
  obtain ⟨R, rfl⟩ := exists_image Y
  obtain ⟨V, lo, hi, rfl⟩ : ∃ V, ball t ≤ V ∧ V ≤ ball 0 ∧ (sub R).relImage V = Z := by
    refine ⟨ball t ⊔ (sub R).relPreimage Z ⊓ ball 0, le_sup_left, sup_le (ball_le_ball p.le) inf_le_right, le_antisymm (fun y m => ?_) fun y m => ?_⟩
    · obtain ⟨x, m, r⟩ := mem_relImage.1 m
      obtain ⟨a, i, b, ⟨n, -⟩, rfl⟩ := Lin.Sub.mem_sup.1 m
      obtain ⟨c, n, s⟩ := mem_relPreimage.1 n
      rw [Hom.map_relImage, twist_sub, twist_ball, add_zero] at k
      simpa using add_mem (k (mem_relImage.2 ⟨a, i, show (sub R).Rel a (y - c) by simpa using r.sub s⟩)) n
    · obtain ⟨x, i, r⟩ := mem_relImage.1 (l m)
      exact mem_relImage.2 ⟨x, SetLike.le_def.1 le_sup_right ⟨mem_relPreimage.2 ⟨y, m, r⟩, i⟩, r⟩
  have v : ball 0 ≲ V := by within
  suffices ∃ c, Tendsto (fun z => len (ball 0) (V ⊔ sub (R.relPreimage (A z)))) γ.ae (𝓝 c) from this.elim fun c t =>
    ⟨_, (t.sub_const _).congr fun z => by rw [Hom.map_relPreimage, len_sup_relPreimage _ hi v, add_sub_cancel_left]⟩
  refine const_of_loss (t := t) (v := fun s z => len (ball 0) (V ⊔ (twist (-s) (lat R)).relPreimage (sub (A z)))) (bdd_len v _) ((a.comap .snd).inf R) .fst
    (fun s => ?_) fun s q z => ?_
  · obtain ⟨c, t⟩ := two (Within.rfl.relImage (R := twist (-s) (lat R)) v) (by rw [Lin.Sub.relImage]; within)
    exact ⟨_, (t.const_add _).congr fun z => (len_sup_relPreimage _ hi v _).symm⟩
  have e : (twist (-s) (lat R)).relPreimage (sub (A z)) = twist (-s) ((lat ((A z).comap .snd ⊓ R)).map .fst) := by simp [Lin.Sub.relPreimage, lat, inf_assoc]
  rw [e, Lin.Sub.relPreimage]
  generalize (A z).comap .snd ⊓ R = X
  have k := len_le_add_gens (Y := ball 0) p.le (by simpa using lo) (lat (X.map .fst)) (twist (-s) ((lat X).map .fst))
  grw [← gens_twist s, gens_le_loss (by simp [twist_twist, twist_zero]) q] at k
  rw [lat.eq_1 (X.map _), ← sup_inf_assoc_of_le _ hi, len_inf_of_le le_rfl] at k
  rw [abs_of_nonpos (sub_nonpos.2 (len_mono_right _ (sup_le_sup_left (twist_le_sub.2 ((lat_map_le ..).trans (lat_le_sub _))) _)))]; linarith

end Rigid
end RankTwoForms.Points
