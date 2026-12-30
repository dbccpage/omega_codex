import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Minimiser
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Proportion

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {M M' Y Z : K.Mod ι} {N R : K.Sub ι} {A A' : P → K.Sub ι} {m m' : P → ℝ}
  {s t θ : ℝ} {S : Set Site}

theorem ValuedField.lies_of_countable [HasLim A] (h : ∀ T : Set Site, T.Countable → Lies T M → (∀ z, On T (A z)) → Lies T Y) (l : Lies S M)
    (a : ∀ z, On S (A z)) : Lies S Y := by
  obtain ⟨⟨T, i, c, l⟩, U, d, -, b⟩ := And.intro (Lies.exists_countable l) (exists_common_sites ⊤ A)
  exact Lies.mono (h (T ∪ S ∩ U) (c.union (d.mono Set.inter_subset_right)) (Lies.inl l) fun z => On.inr (On.inter (a z) (b z)))
    (Set.union_subset i Set.inter_subset_left)

namespace Weight

variable (w : Weight P)

theorem lenShare_vanish_self (M : K.Mod ι) (A : P → K.Sub ι) (h : ∀ z, 0 ≤ m z) (b : M ≲ ball 0 := by within) :
    w.lenShare (vanish M A m) M = w fun z => m z * exc (span M) (A z) := w.congr fun z => len_target M _ (h z)

theorem lenShare_vanish_const (M : K.Mod ι) (A : P → K.Sub ι) (h : 0 ≤ t) (b : M ≲ ball 0 := by within) :
    w.lenShare (vanish M A fun _ => t) M = t * w.share A (span M) := (w.lenShare_vanish_self M A fun _ => h).trans (w.const_mul ..)

theorem lenShare_vanish_le (i : Y ≤ M) (A : P → K.Sub ι) (h : ∀ z, m z ≤ t) (p : 0 ≤ t := by positivity) (b : Y ≲ ball 0 := by within)
    (d : Bdd m := by fun_prop) : w.lenShare (vanish M A m) Y ≤ t * w.share A (span Y) :=
  (w.mono (fun z => len_le_of_sub_le p (((twist t).mono i).trans (twist_le_vanish (h z))) sub_le_vanish) (bdd_len Y (vanish M A m))).trans_eq (w.const_mul ..)

theorem lenShare_vanish_mono (i : Y ≤ Z) (h : ∀ z, m z ≤ m' z) (v : Z ≲ M := by within) (d : Bdd m' := by fun_prop) :
    w.lenShare (vanish M A m) Y ≤ w.lenShare (vanish M A m') Z := w.lenShare_mono (fun z => vanish_le_vanish (h z)) i

theorem lenShare_vanish_le_add (M : K.Mod ι) (A : P → K.Sub ι) (m m' : P → ℝ) (Y) (v : Y ≲ M := by within) (b : Y ≲ ball 0 := by within)
    (d : Bdd m := by fun_prop) (d' : Bdd m' := by fun_prop) :
    w.lenShare (vanish M A m) Y ≤ w.lenShare (vanish M A m') Y + w fun z => max (m z - m' z) 0 * exc (span Y) (A z) :=
  (w.mono (fun _ => len_target_le_add Y M _ _ _) (bdd_len Y (vanish M A m)) ((bdd_len Y (vanish M A m')).add
    (by fun_prop : Bdd fun z => max (m z - m' z) 0 * exc (span Y) (A z)))).trans_eq (w.map_add ..)

theorem lenShare_vanish_twist (M : K.Mod ι) (A : P → K.Sub ι) (m : P → ℝ) (t Y) (v : Y ≲ M := by within) :
    w.lenShare (vanish M A m) (twist t Y) = w.lenShare (vanish M A fun z => m z - t) Y :=
  w.congr fun z => by rw [len_twist_left t Y _ (by unfold vanish; within), twist_vanish]; rfl

theorem lenShare_vanish_max (i : Y ≤ M) (A : P → K.Sub ι) (m : P → ℝ) :
    w.lenShare (vanish M A fun z => max (m z) 0) Y = w.lenShare (vanish M A m) Y :=
  w.congr fun z => by rw [vanish_max]; exact len_inf_of_le (i.trans (le_vanish le_rfl))

theorem lenShare_vanish_of_nonpos (i : Y ≤ M) (A : P → K.Sub ι) (h : ∀ z, m z ≤ 0) : w.lenShare (vanish M A m) Y = 0 :=
  w.lenShare_eq_zero fun z => i.trans (le_vanish (h z))

theorem convexOn_lenShare (M : K.Mod ι) (A : P → K.Sub ι) (m m' : P → ℝ) (Y) (v : Y ≲ M := by within) (d : Bdd m := by fun_prop)
    (d' : Bdd m' := by fun_prop) : ConvexOn ℝ .univ fun t => w.lenShare (vanish M A fun z => m z + t * m' z) Y := by
  refine ⟨convex_univ, fun x _ y _ a b p q e => ?_⟩
  have B (t : ℝ) := bdd_len Y (vanish M A fun z => m z + t * m' z)
  simp only [smul_eq_mul, lenShare, ← const_mul, ← map_add]
  refine w.mono (fun z => le_of_eq_of_le ?_ ((convexOn_len_target Y M (A z)).2 trivial trivial p q e)) (B _)
    (((Bdd.const a).mul (B x)).add ((Bdd.const b).mul (B y)))
  exact congrArg (fun t => len Y (twist t M ⊔ sub (A z))) (by simp only [smul_eq_mul]; linear_combination -m z * e)

theorem lenShare_vanish_of_share (h : w.share A R = 0) (i : Y ≤ sub R) (v : Y ≲ M := by within) (b : Y ≲ ball 0 := by within)
    (d : Bdd m := by fun_prop) : w.lenShare (vanish M A m) Y = 0 := by
  obtain ⟨t, p, l⟩ := (WithinAll.vanish (A := A) d v).exists_pos
  refine le_antisymm ((w.mono (fun z => len_le_of_sub_le p.le (l z) sub_le_vanish) (bdd_len Y (vanish M A m))).trans ?_) (w.lenShare_nonneg _ _)
  grw [const_mul, ← share_def, w.share_le_share A (span_le_iff.2 i), h, mul_zero]

theorem lenShare_vanish_inf (y : Y ≤ sub N) (i : M ≤ sub N) (A : P → K.Sub ι) (m) :
    w.lenShare (vanish M (fun z => N ⊓ A z) m) Y = w.lenShare (vanish M A m) Y := w.lenShare_congr fun _ => inf_vanish y i

theorem lenShare_vanish_lat (y : Y ≤ sub N) (a : ∀ z, A z ≤ N) (m) : w.lenShare (vanish (lat N) A m) Y = w.lenShare (vanish (ball 0) A m) Y :=
  w.lenShare_congr fun z => inf_vanish_lat y (a z)

theorem mul_shareAt (M : K.Mod ι) (A : P → K.Sub ι) (Y) (p : 0 < θ := by positivity) :
    θ * w.shareAt θ M A Y = w.lenShare (vanish M A fun _ => θ) Y := mul_div_cancel₀ _ p.ne'

theorem shareAt_self (θ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (b : M ≲ ball 0 := by within) :
    w.shareAt θ M A M = w.share A (span M) := by rw [shareAt, w.lenShare_vanish_const M A p.le, mul_div_cancel_left₀ _ p.ne']

theorem shareAt_nonneg (θ : ℝ) (M : K.Mod ι) (A : P → K.Sub ι) (Y) (p : 0 ≤ θ := by positivity) (v : Y ≲ M := by within) : 0 ≤ w.shareAt θ M A Y :=
  div_nonneg (w.lenShare_nonneg _ _) p

theorem shareAt_le_share (θ : ℝ) (i : Y ≤ M) (A : P → K.Sub ι) (p : 0 < θ := by positivity) (b : Y ≲ ball 0 := by within) :
    w.shareAt θ M A Y ≤ w.share A (span Y) := (div_le_iff₀' p).2 (w.lenShare_vanish_le i A fun _ => le_rfl)

theorem shareAt_mono (h : s ≤ θ) (i : Y ≤ Z) (j : Z ≤ M) (A : P → K.Sub ι) (p : 0 < s := by positivity) : w.shareAt s M A Y ≤ w.shareAt θ M A Z := by
  grw [shareAt, w.lenShare_le_lenShare _ i]
  simpa [shareAt, w.lenShare_vanish_of_nonpos j A fun _ => le_rfl] using
    (w.convexOn_lenShare M A (fun _ => 0) (fun _ => 1) Z).secant_mono (a := 0) trivial trivial trivial p.ne' (p.trans_le h).ne' h

theorem shareAt_ball (θ : ℝ) (A : P → K.Sub ι) (X) : w.shareAt θ (ball 0) A (lat X) = w fun z => excMod θ X (A z) := by
  simp [shareAt, lenShare, excMod, vanish_ball, sup_comm]

theorem shareAt_lat (θ : ℝ) (i : R ≤ N) (a : ∀ z, A z ≤ N) : w.shareAt θ (lat N) A (lat R) = w fun z => excMod θ R (A z) := by
  rw [shareAt, w.lenShare_vanish_lat (by simpa) a, ← shareAt, shareAt_ball]

theorem le_deep_iff (d : Bdd m := by fun_prop) : Y ≤ w.deep M A m ↔ Y ≤ M ∧ w.lenShare (vanish M A m) Y = 0 := w.le_lenKer_iff

theorem deep_le (M : K.Mod ι) (A : P → K.Sub ι) (m) : w.deep M A m ≤ M := w.lenKer_le _ _

theorem within_deep (M : K.Mod ι) (A : P → K.Sub ι) (m) (d : Bdd m := by fun_prop) : M ≲ w.deep M A m := w.within_lenKer _ _

@[gcongr] theorem deep_mono (i : M ≤ M') (a : ∀ z, A z ≤ A' z) (h : ∀ z, m' z ≤ m z) (d : Bdd m := by fun_prop) : w.deep M A m ≤ w.deep M' A' m' := by
  refine w.le_lenKer ((w.deep_le M A m).trans i) ?_ ((WithinAll.vanish d .rfl).mono fun z => vanish_le_vanish (h z))
  simpa using w.lenShare_mono (fun _ => vanish_mono i a h) le_rfl (.vanish d (w.deep_le M A m).within)

theorem deep_anti (M : K.Mod ι) (A : P → K.Sub ι) (h : ∀ z, m' z ≤ m z) (d : Bdd m := by fun_prop) : w.deep M A m ≤ w.deep M A m' :=
  w.deep_mono le_rfl (fun _ => le_rfl) h

theorem twist_le_deep (M : K.Mod ι) (A : P → K.Sub ι) (h : ∀ z, m z ≤ t) (p : 0 ≤ t := by positivity) : twist t M ≤ w.deep M A m :=
  w.le_lenKer_of_le (twist_le M p) (fun z => twist_le_vanish (h z)) ⟨t, fun z => twist_le_vanish (h z)⟩

theorem deep_of_nonpos (M : K.Mod ι) (A : P → K.Sub ι) (h : ∀ z, m z ≤ 0) : w.deep M A m = M :=
  (w.deep_le ..).antisymm (by simpa using w.twist_le_deep M A h)

@[simp] theorem deep_zero (M : K.Mod ι) (A : P → K.Sub ι) : w.deep M A (fun _ => 0) = M := w.deep_of_nonpos M A fun _ => le_rfl

theorem deep_max (M : K.Mod ι) (A : P → K.Sub ι) (m m' : P → ℝ) (d : Bdd m := by fun_prop) (d' : Bdd m' := by fun_prop) :
    w.deep M A (fun z => max (m z) (m' z)) = w.deep M A m ⊓ w.deep M A m' := by rw [deep, vanish_max, w.lenKer_inf M (vanish M A m) (vanish M A m')]

theorem twist_deep (t) (M : K.Mod ι) (A : P → K.Sub ι) (m : P → ℝ) (d : Bdd m := by fun_prop) : twist t (w.deep M A m) = w.deep (twist t M) A m := by
  simp [deep, w.twist_lenKer t M (vanish M A m)]

theorem twist_inf_deep (M : K.Mod ι) (A : P → K.Sub ι) (m : P → ℝ) (p : 0 ≤ t) (d : Bdd m := by fun_prop) :
    twist t M ⊓ w.deep M A m = twist t (w.deep M A fun z => m z - t) := by
  rw [← w.lenKer_of_le (twist_le M p) _, w.twist_deep t M A _]; simp [deep]

theorem twist_deep_le (M : K.Mod ι) (A : P → K.Sub ι) (h : ∀ z, m' z ≤ m z + t) (p : 0 ≤ t := by positivity) (d : Bdd m := by fun_prop) :
    twist t (w.deep M A m) ≤ w.deep M A m' :=
  .trans (by simpa using (w.twist_inf_deep M A (fun z => m z + t) p).ge.trans inf_le_right) (w.deep_anti M A h)

theorem inf_le_deep (h : w.share A R = 0) (M : K.Mod ι) (m : P → ℝ) (b : M ≲ ball 0 := by within) (d : Bdd m := by fun_prop) :
    M ⊓ sub R ≤ w.deep M A m := (w.le_deep_iff).2 ⟨inf_le_left, w.lenShare_vanish_of_share h inf_le_right⟩

theorem move_deep (g) (M : K.Mod ι) (A : P → K.Sub ι) (m : P → ℝ) (d : Bdd m := by fun_prop) :
    move g (w.deep M A m) = w.deep (move g M) (fun z => perm g (A z)) m := by simp [deep, w.move_lenKer g M (vanish M A m)]

theorem lies_deep [HasLim A] (l : Lies S M) (a : ∀ z, On S (A z)) (m : P → ℝ) (d : Bdd m := by fun_prop) : Lies S (w.deep M A m) :=
  lies_of_countable (fun _ c l a => w.lies_lenKer c l fun z => Lies.vanish l (a z)) l a

end Weight
end RankTwoForms
