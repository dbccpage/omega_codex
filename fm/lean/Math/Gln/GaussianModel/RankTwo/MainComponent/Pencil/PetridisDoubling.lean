import Gln.GaussianModel.RankTwo.MainComponent.Pencil.PointSeparation
import Gln.GaussianModel.RankTwo.MainComponent.Grid.ExplicitRing
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Defs
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace RankTwoForms.Component.Column
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset
open GaussianFoundations.Laurent (Op)

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} {R R' S T : Set Site} {Y Z : K.Mod Unit} {N V : K.Sub Unit} {Θ μ η : ℝ} {π : Op K}

def pull (π : Op K) (Z : K.Mod Unit) : K.Mod Unit := (sub π.graph).relPreimage Z

theorem exists_app (π : Op K) : ∃ f : _ → _, ∀ x y, (sub π.graph).Rel x y ↔ f x = y :=
  ⟨fun x _ => π.map sub (x ()), fun _ _ => by rw [← Op.graph_map, Op.rel_graph, Laurent.unit_fun_eq]⟩

theorem gc_pull (π : Op K) : GaloisConnection (opImage π) (pull π) := fun Y Z => by
  obtain ⟨f, e⟩ := exists_app π
  simp [SetLike.le_def, opImage, pull, e]

theorem len_pull (w : opImage π Y ≲ Z := by within) : len Y (pull π Z) = len (opImage π Y) Z := by
  obtain ⟨t, l⟩ := id w
  have v : Y ≲ pull π Z := ⟨t, (gc_pull π).le_u (by simpa [opImage] using l)⟩
  exact le_antisymm ((len_mono_left ((gc_pull π).le_u_l Y) _ (Within.rfl.relPreimage w)).trans (len_relPreimage_le _ _ _ w))
    ((len_mono_right _ ((gc_pull π).l_u_le Z) (Within.rfl.relImage v)).trans (len_relImage_le _ _ _ v))

theorem opImage_sub (i : Indep N π.graph := by sites) : opImage π (sub N) ≤ sub N := by
  rw [opImage, ← Hom.map_relImage]
  refine sub.mono fun y m => ?_
  obtain ⟨x, m, e⟩ := mem_relImage.1 m
  convert Op.apply_mem i m; exact (Op.rel_graph.1 e).symm

structure Double (R R' : Set Site) (k : α → K.Sub Unit) (μ η : ℝ) where
  g : Equiv.Perm Site
  π : Op K
  U : K.Sub Unit
  on_ker (r) : On R (k r)
  excessColumnKerEq (r) : exc ⊤ (k r) = μ
  disjoint : Disjoint R R'
  copy : g '' R ⊆ R'
  on_graph : On (R ∪ R') π.graph
  on_jets : On R' U
  large : η ^ 2 * μ ≤ rk U
  image_le : opImage π (ball 0) ≤ lat U
  keeps (r) : π.graph.relImage (k r) ≤ k r
  small (r) : exc (π.graph.relImage (perm g (k r))) (k r) ≤ 3 * η * μ * rk U
  onto (r) : ∃ E, On R' E ∧ rk E ≤ rk U ∧ twist η (lat U) ≤ opImage π (lat E) ⊔ sub (k r)

structure System (S : Set Site) (N : K.Sub Unit) (A : α → K.Sub Unit) (n : ℝ) : Prop where
  source : On S N
  kernel (r) : On S (A r)
  le (r) : A r ≤ N
  rank (r) : exc N (A r) = n

namespace Double
variable {k A B : α → K.Sub Unit} (d : Double R R' k μ η) {n v x : ℝ}

theorem image_ball (Θ) : opImage d.π (ball Θ) ≤ ball Θ := by simpa [opImage] using (twist Θ).mono (d.image_le.trans (lat_le_ball _))

def value (A : α → K.Sub Unit) (Θ : ℝ) (Y : K.Mod Unit) (r : α) : ℝ := len (opImage d.π Y) (ball Θ ⊔ sub (k r ⊔ A r))

variable (h : System S N A n) (off : Disjoint S (R ∪ R'))
include h off

theorem image_lat (y : Y ≤ lat N) : opImage d.π Y ≤ lat N ⊓ sub d.U := by
  have a := ((gc_pull d.π).monotone_l (y.trans (lat_le_sub N))).trans (opImage_sub (by sites [h.source, d.on_graph]))
  have b := ((gc_pull d.π).monotone_l (y.trans (lat_le_ball N))).trans d.image_le
  unfold lat at *; order

theorem image_point (Θ r) : opImage d.π (ball Θ ⊔ sub (k r ⊔ A r)) ≤ ball Θ ⊔ sub (k r ⊔ A r) := by
  simp only [Hom.map_sup, (gc_pull d.π).l_sup]
  exact sup_le_sup (d.image_ball Θ) (sup_le_sup (by simpa [opImage] using sub.mono (d.keeps r)) (opImage_sub (by sites [h.kernel r, d.on_graph])))

theorem value_le (p : 0 ≤ Θ) (y : Y ≤ lat N) (r) : d.value A Θ Y r ≤ Θ * (μ * n) := by
  grw [value, (d.image_lat h off y).trans inf_le_left, len_point (h.le r) _ p (by sites [h.source, h.kernel r, d.on_ker r]), d.excessColumnKerEq, h.rank]

theorem le_value (p : 0 ≤ η) (y : Y ≤ lat N) (_ : Lies R'ᶜ Y) (r) : rk d.U * (len Y (ball Θ ⊔ sub (k r ⊔ A r)) - η * (μ * n)) ≤ d.value A Θ Y r := by
  obtain ⟨E, _, few, onto⟩ := d.onto r
  have := h.source; have := h.kernel r; have := d.on_ker r; have := d.on_graph; have := d.on_jets; have := d.disjoint
  have loss : len (lat N) (twist η (lat N) ⊔ (ball Θ ⊔ sub (k r ⊔ A r))) ≤ η * (μ * n) := by
    refine (len_mono_right _ (sup_le_sup_left le_sup_right _)).trans_eq ?_
    rw [← d.excessColumnKerEq r, ← h.rank r, ← excess_inf_sup_of_on_compl₂ (S := R) (by sites) (by sites) (by sites) (by sites), top_inf_eq, ← lat_sup_sub, ← len_twist_eq_fibreRank _ p,
      (twist η).map_sup, twist_sub, len_sup_of_le le_sup_right]
  have keeps := d.image_point h off Θ r
  have : Lies R'ᶜ (ball Θ ⊔ sub (k r ⊔ A r)) := by sites
  have : ball Θ ≤ ball Θ ⊔ sub (k r ⊔ A r) := le_sup_left
  have ker : sub (k r) ≤ ball Θ ⊔ sub (k r ⊔ A r) := le_sup_of_le_right (by simp)
  unfold value
  generalize ball Θ ⊔ sub (k r ⊔ A r) = Z at *
  have lE : lat E • lat N ≤ lat N := smul_le_self (lat_le_ball _)
  have lY : lat E • (Y ⊔ Z) ≤ Y ⊔ Z := smul_le_self (lat_le_ball _)
  have iY := d.image_lat h off y; have iE := d.image_lat h off lE
  have a : lat d.U • twist η (lat N) ≤ opImage d.π (lat E • lat N) ⊔ Z := by
    rw [smul_twist, ← twist_smul, ← mul_eq_smul, ← mul_eq_smul, mul_comm, mul_comm (lat E), mul_eq_smul, mul_eq_smul]
    unfold opImage at onto ⊢
    refine (smul_le_right onto).trans ?_
    rw [smul_sup_eq, smul_relImage]
    exact sup_le_sup inf_le_left (by simpa using inf_le_of_right_le ker)
  have b : rk d.U * len (twist η (lat N)) Z ≤ len (opImage d.π (lat E • lat N)) Z := by
    simpa [exc, rk_bot] using (len_lat_smul (N := d.U) bot_le (twist η (lat N)) Z).ge.trans (by simpa using len_mono_left a Z)
  have c : len (opImage d.π (lat E • lat N)) (opImage d.π Y ⊔ Z) ≤ rk d.U * len (lat N) (Y ⊔ Z) := by
    have := len_nonneg (lat N) (Y ⊔ Z)
    grw [← len_pull, ← few, ← fibreRank_lat, ← len_smul_right _ _ _]
    exact len_mono_right _ (lY.trans ((gc_pull _).le_u (by grw [(gc_pull _).l_sup, keeps]))) (Within.rfl.smul (by within))
  have t := len_triangle (opImage d.π (lat E • lat N)) (opImage d.π Y ⊔ Z) Z
  rw [len_sup] at t; have := rk_nonneg d.U
  linear_combination b + c + t + rk d.U * (loss + len_eq_of_le_left (twist_le (lat N) p) Z - len_eq_of_le_left y Z)

theorem len_le [DecidableEq α] {s : Finset α} (y : Y ≤ lat N ⊓ van (k ⊔ A) Θ s) (t u : Finset α) : len (opImage d.π Y) (van (k ⊔ A) Θ u) ≤
    ∑ r ∈ t, d.value A Θ Y r + rk d.U * len (lat N ⊓ van (k ⊔ A) Θ (s ∪ t)) (van (k ⊔ A) Θ u) := by
  have i := d.image_lat h off (y.trans inf_le_left)
  have j : opImage d.π Y ≤ van (k ⊔ A) Θ s :=
    Finset.le_inf fun r m => ((gc_pull _).monotone_l (y.trans (inf_le_of_right_le (inf_le m)))).trans (d.image_point h off Θ r)
  have b := ball_le_van (k ⊔ A) Θ
  have o (s) : Lies R'ᶜ (van (k ⊔ A) Θ s) := lies_van _ _ fun r => by rw [Pi.sup_apply]; sites [d.on_ker r, h.kernel r, d.disjoint]
  have := d.on_jets; have := h.source
  refine (len_mono_right _ (inf_le_right (a := van (k ⊔ A) Θ t))).trans ?_
  rw [len_inf_eq _ _ _]
  refine add_le_add (len_finsetInf_le _ _ _) ?_
  have e := len_lat_smul (N := d.U) bot_le (lat N ⊓ van (k ⊔ A) Θ (s ∪ t)) (van (k ⊔ A) Θ u)
  rw [lat_smul] at e; simp [exc, rk_bot] at e
  refine (len_mono_left ?_ _).trans_eq e
  rw [show van (k ⊔ A) Θ (s ∪ t) = van (k ⊔ A) Θ s ⊓ van (k ⊔ A) Θ t from inf_union]; clear * - i j; order

theorem le_len (b : System T V B v) (_ : Disjoint T (S ∪ R ∪ R')) (p : 0 ≤ Θ) (n0 : 0 ≤ μ * n) (y : Y ≤ lat N) (_ : Lies (T ∪ R')ᶜ Y) {t u : Finset α}
    (ratio : HasRatio T (lat V) x Y (van (k ⊔ A ⊔ B) Θ t)) (i : t ⊆ u) :
    v * (∑ r ∈ t, d.value A Θ Y r - #t * (3 * η * Θ * (μ * n) * rk d.U)) ≤ x * len (opImage d.π Y) (van (k ⊔ A) Θ u) +
      μ * n * (Θ + 1) * (#t * (μ * v) - len (lat V) (van (fun r => perm d.g (k r) ⊔ B r) 1 t)) := by
  have iY := (d.image_lat h off y).trans inf_le_left
  have keeps := d.image_point h off Θ
  have ⟨_, _, lA, rN⟩ := h; have ⟨_, _, lB, rV⟩ := b; have ok := d.on_ker; have := d.on_graph; have := d.disjoint
  have og (r) : On R' (perm d.g (k r)) := On.mono (On.image (ok r) _) d.copy
  obtain ⟨k', ek⟩ : ∃ k' : α → K.Sub Unit, ∀ r, k' r = d.π.graph.relImage (perm d.g (k r)) ⊔ k r := ⟨_, fun _ => rfl⟩
  have ok' (r) : On (R ∪ R') (k' r) := by rw [ek]; sites [og r]
  have lk (r) : ball Θ ⊔ sub (k r ⊔ A r) ≤ ball Θ ⊔ sub (k' r ⊔ A r) := by gcongr; simp [ek]
  have near (r) : d.value A Θ Y r - 3 * η * Θ * (μ * n) * rk d.U ≤ len Y (pull d.π (ball Θ ⊔ sub (k' r ⊔ A r))) := by
    have e := len_eq_of_le_right (lat N) (lk r)
    rw [len_point (lA r) _ p, len_point (lA r) _ p, rN] at e
    have s : exc ⊤ (k r) - exc ⊤ (k' r) ≤ 3 * η * μ * rk d.U := by simpa [exc, ek] using d.small r
    rw [len_pull, value, len_eq_of_le_right _ (lk r)]
    linarith [len_mono_left (inf_le_inf_right (ball Θ ⊔ sub (k' r ⊔ A r)) iY) (ball Θ ⊔ sub (k r ⊔ A r)),
      mul_le_mul_of_nonneg_left s (mul_nonneg p (rN r ▸ exc_nonneg ..) : 0 ≤ Θ * n)]
  have split := mul_sum_le_len (T := T ∪ R') (Θ := Θ + 1) (c := μ * n) (k := fun r => perm d.g (k r)) (A := fun r => k r ⊔ A r)
    (Z := fun r => pull d.π (ball Θ ⊔ sub (k' r ⊔ A r))) t lB (y.trans (lat_le_ball _))
    (fun r => (gc_pull _).le_u <| by
      rw [Hom.map_sup, sup_left_comm, (gc_pull _).l_sup]
      exact sup_le (le_sup_of_le_right (by simp [opImage, ek, sup_assoc])) (((gc_pull _).monotone_l (by gcongr; simp)).trans ((keeps r).trans (lk r))))
    (fun r => by
      rw [← d.excessColumnKerEq r, ← rN r, ← excess_inf_sup_of_on_compl₂ (S := R) (by sites) (by sites) (by sites) (by sites), top_inf_eq]; grw [(le_lat_iff.1 y).1])
    (by sites) (by sites) (fun r => On.inr (og r)) (by sites) (by sites) (by unfold pull; sites)
  rw [sum_congr rfl fun r _ => len_point (lB r) (perm d.g (k r)) (by positivity : 0 ≤ Θ + 1) (by sites [og r])] at split
  simp only [rV, show ∀ r, exc ⊤ (perm d.g (k r)) = μ by simpa [exc] using d.excessColumnKerEq, sum_const, nsmul_eq_mul] at split
  have lower := sum_le_sum fun r (_ : r ∈ t) => mul_le_mul_of_nonneg_left (near r) (rV r ▸ exc_nonneg .. : 0 ≤ v)
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul] at lower
  have bZ := ball_le_van (k ⊔ A) Θ u; have bJ := ball_le_van (k ⊔ A ⊔ B) Θ t
  have oZ : Lies Tᶜ (van (k ⊔ A) Θ u) := lies_van _ _ fun r => by rw [Pi.sup_apply]; sites
  have bW := (gc_pull _).le_u ((d.image_ball Θ).trans bZ)
  have oW : Lies Tᶜ (pull d.π (van (k ⊔ A) Θ u)) := by unfold pull; sites
  have lV : lat V • Y ≤ Y := smul_le_self (lat_le_ball _)
  have upper : len (lat V • Y) (t.inf fun r => pull d.π (ball Θ ⊔ sub (k' r ⊔ A r)) ⊔ sub (B r)) ≤ x * len (opImage d.π Y) (van (k ⊔ A) Θ u) := by
    rw [← len_pull, ← len_inf Y]
    refine (len_mono_right _ (Finset.le_inf fun r m => sup_le ?_ ((inf_le m).trans ?_))).trans (ratio _ inf_le_left (by within) (by sites))
    · exact le_sup_of_le_left ((smul_le_self (lat_le_ball _)).trans (inf_le_of_right_le ((gc_pull _).monotone_u ((inf_le (i m)).trans (lk r)))))
    · grw [← (gc_pull _).le_u ((keeps r).trans (lk r))]; simp [sup_assoc]
  linear_combination lower + split + upper + μ * n * len_van_le_mul (Θ := Θ + 1) (fun r => perm d.g (k r) ⊔ B r) t (lat_le_ball V) (by linarith)

end Double
end RankTwoForms.Component.Column
