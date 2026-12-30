import Gln.GaussianModel.SteinbergForms.Local.TubeConfigurations
import Gln.GaussianModel.RankTwo.Leaf.Jensen.FactorReplacement
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.TransversalPreimages
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section
namespace SteinbergForms.Local.Slow
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Set Theta Lengths
open scoped Topology
open SteinbergRankThree.Datum (ℓ)
variable {K : Lin} [Tensor K] [ValuedField K] {α I J : Type} [Finite α] {θ e β : ℝ} {𝒱 : Ultrafilter I}

theorem len_inside (p : 0 < θ) (X Z : K.Sub Unit) : len (lat X ⊓ (sub Z ⊔ ball θ)) (ball θ) = θ * (rk X - excMod θ X Z) := by
  have := len_eq_of_le_right (lat X) (le_sup_right : ball θ ≤ sub Z ⊔ ball θ)
  rw [len_lat_ball X p.le] at this; rw [excMod, mul_sub, mul_div_cancel₀ _ p.ne']; linarith

theorem excMod_eq (p : 0 < θ) (X Z : K.Sub Unit) : excMod θ X Z = ValuedField.test θ (.fst + .snd) (X.prod Z) - rk Z := by
  have a := len_sup_eq (lat X) (lat Z) (ball θ)
  have b : θ * ValuedField.test θ (.fst + .snd) (X.prod Z) = len (lat X ⊔ lat Z) (ball θ) := by rw [mul_test _ _, lat_prod, ← Lin.Sub.sup_eq_map]
  have c : len (lat X) (lat Z ⊔ ball θ) = len (lat X) (sub Z ⊔ ball θ) := by
    rw [sup_comm, lat.eq_1 Z, ← sup_inf_assoc_of_le _ (ball_le_ball p.le), len_inf_of_le (lat_le_ball X), sup_comm]
  rw [len_lat_ball Z p.le] at a; rw [excMod, div_eq_iff p.ne']; linarith

theorem tendsto_excMod (V : ValuedPow 𝒱 1 K) (p : 0 < θ) (X Z : I → K.Sub Unit) [HasLim (K := fun _ => K) X] [HasLim (K := fun _ => K) Z] :
    Tendsto (fun m => excMod θ (X m) (Z m)) 𝒱 (𝓝 (excMod θ (V.lim X) (V.lim Z))) := by
  simp only [excMod_eq p, ← V.lim_prod]; exact (by simpa [Tests.of] using V.tendsto_test (.fst + .snd) (fun m => (X m).prod (Z m)) p :
    Tendsto (fun m => ValuedField.test θ (.fst + .snd) ((X m).prod (Z m))) _ (𝓝 (ValuedField.test θ (.fst + .snd) (V.point (ulim 𝒱 fun m => (X m).prod (Z m)))))).sub (V.tendsto_rk Z)

variable [SteinbergRankThree.Datum] {σ : Scale} [AdicField σ K]

theorem le_test_add_test_add_rank_sub {κ : σ → Type} {ρ : Option α → σ → Type} [∀ i, Fintype (κ i)] [HasChart κ] (a : ∀ j i, Matrix (ρ j i) (κ i) Cl) (Y : α → K.Sub Unit) (X Z) (p : 0 < θ)
    (q : 0 < e) (h : Local.test (fun _ : Unit => a none) (fun _ => (⊥ : K.Sub Unit)) (θ / e) + e ≤ β) :
    Local.test a (·.elim ⊥ Y) θ + Local.test a (·.elim ⊤ Y) θ ≤ Local.test a (·.elim X Y) θ + Local.test a (·.elim Z Y) θ + β * (rk X - excMod θ X Z) := by
  obtain ⟨U, u, o⟩ := exists_on_family (Sum.elim ![X, Z] Y)
  obtain ⟨R, f, d⟩ := exists_fits κ Y u
  have off {W : K.Sub Unit} (h : On U W) := On.mono h d.subset_compl_right
  set s := ops K R a none with hs
  let S := ball 0 ⊓ opSol (fun j => ops K R a (some j)) Y θ
  let P (W : K.Sub Unit) := s.val.submodulePreimage (sub W ⊔ ball θ)
  have int (t) : s.val.act (ball t) ≤ ball t := act_le_iff.2 (Bop.ball_le_preact (norm_ops none) t)
  have full (W) : ball θ ≤ P W := act_le_iff.1 (le_sup_of_le_right (int θ))
  have wi {M N : K.Mod Unit} (a : M ≤ ball 0) (b : ball θ ≤ N) : M ≲ N := ⟨θ, by grw [a]; simpa⟩
  have L {W} (w : On U W) : Local.length a (·.elim W Y) θ = len (ball 0) (opSol (fun j => ops K R a (some j)) Y θ) + len S (P W) := by
    rw [length_chart (R := R) ⟨f.one, fun j => by cases j; exacts [off w, f.off _]⟩, opLength,
      show opSol (ops K R a) (·.elim W Y) θ = opSol (fun j => ops K R a (some j)) Y θ ⊓ P W from by
        ext; simp [mem_opSol, Option.forall, P, mem_preact, hs, and_comm]]
    exact len_inf_eq _ _ _ (wi le_rfl (le_inf (ball_le_opSol (fun _ => norm_ops _) Y θ) (full W)))
  obtain ⟨Q, oQ, le, r⟩ := RankTwoForms.Leaf.Jensen.exists_subspace (M := s.val.act (ball 0)) (N := ball θ) (sub_le_ball_iff.1 ((sub_core_le _).trans (int 0))) u
    ((Lies Uᶜ).prod (Lies.act (lies_ball ..) ((on_ordOp ..).mono d.subset_compl_left)) (lies_ball ..))
  have G : rk Q ≤ β := by
    have t := div_pos p q
    have a₁ := mul_gens_le_len (s.val.act (ball 0)) (twist (θ / e) (ball θ)) t.le
    have a₂ := length_le_add (fun _ : Unit => a none) (fun _ => (⊥ : K.Sub Unit)) (le_add_of_nonneg_right (a := θ / e) p.le)
    rw [length_chart (R := R) ⟨f.one, fun _ => Class.bot _⟩, opLength, show opSol (ops K R fun _ : Unit => a none) (fun _ => ⊥) (θ / e + θ) =
      s.val.submodulePreimage (twist (θ / e) (ball θ)) from by ext; simp [mem_opSol, mem_preact, hs, add_comm], RankTwoForms.Integers.len_preact (by within)] at a₂
    rw [gens_twist] at a₁
    grw [r, ← h, Local.test, div_add' _ _ _ t.ne', le_div_iff₀ t, mul_div_cancel₀ _ q.ne']; linarith
  let N := lat X ⊓ (sub Z ⊔ ball θ) ⊔ ball θ
  have key : len (S ⊓ (P X ⊓ P Z)) (P ⊥) ≤ rk Q * len N (ball θ) := by
    rw [← len_inf_pow (Y := N) (S := U) ((Lies U).sup ((Lies U).inf (lies_lat.2 (o (.inl 0))) ((Lies U).sup (lies_sub.2 (o (.inl 1))) (lies_ball ..))) (lies_ball ..)) (lies_ball ..) (by within) oQ]
    have i : s.val.act (S ⊓ (P X ⊓ P Z)) ≤ s.val.act (ball 0) := by gcongr; exact inf_le_left.trans inf_le_left
    rw [show P ⊥ = s.val.submodulePreimage (ball θ) by simp [P], RankTwoForms.Integers.len_preact (wi (i.trans (int 0)) le_rfl), ← len_sup' (N ⊓ _)]
    refine len_mono_left ?_ _ (wi (by grw [inf_le_left]; simp [N, ball_le_ball p.le, inf_le_of_left_le (lat_le_ball X)]) le_rfl)
    have x : s.val.act (S ⊓ (P X ⊓ P Z)) ≤ sub X ⊔ ball θ := act_le_iff.2 (inf_le_right.trans inf_le_left)
    have z : s.val.act (S ⊓ (P X ⊓ P Z)) ≤ sub Z ⊔ ball θ := act_le_iff.2 (inf_le_right.trans inf_le_right)
    rw [Lin.Sub.pow_unit, inf_comm N, ← sup_inf_assoc_of_le _ le_sup_right, sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ le_sup_right, lat, ← sup_inf_assoc_of_le _ (ball_le_ball p.le)]
    exact le_inf (i.trans (le.trans (sup_le_sup_left inf_le_right _))) (le_inf (le_inf (x.trans_eq (sup_comm ..)) (i.trans (int 0))) z)
  rw [len_sup_of_le le_rfl] at key
  replace key := key.trans (mul_le_mul_of_nonneg_right G (len_nonneg ..))
  have mono (W) : P ⊥ ≤ P W := by unfold P; gcongr; simp
  have a₁ := len_eq_of_le_right S (le_inf (mono X) (mono Z)) (wi inf_le_left (full ⊥))
  have a₂ := len_inf_le S (P X) (P Z) (wi inf_le_left (le_inf (full _) (full _)))
  simp only [Local.test, ← add_div]
  rw [div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p, L (Class.bot _), L (Class.top _), L (W := X) (o (.inl 0)), L (W := Z) (o (.inl 1)), show len S (P ⊤) = 0 from len_of_le (act_le_iff.1 (by simp))]
  rw [len_inside p] at key; linarith

end SteinbergForms.Local.Slow
