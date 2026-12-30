import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.NarrowSectionRows
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Main02
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.LatticeMaps

noncomputable section

namespace SteinbergForms.Pure

open GaussianFoundations Maass RankTwoForms ValuedField Lin.Sub Filter Filling Tame
open SteinbergRankThree (Bop)
open Cover.Rational (total)
open Cover (rowOf)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem hasMap_diag)

variable {K : Lin} [Tensor K] [ValuedField K] {ι J : Type} [Fintype ι] [Fintype J] {S : Set Site} {R : K.Sub ι} {b : ℝ}

theorem image_cotuple {L : Lin} (a : J → L.Map ι ι) (M : J → L.Sub ι) : (Lin.Map.cotuple a).image (.pi M) = Finset.univ.sup fun j => (a j).image (M j) := by
  classical
  refine le_antisymm (fun x => ?_) (Finset.sup_le fun j _ x => ?_) <;> simp only [Lin.Map.mem_image] <;> rintro ⟨z, m, rfl⟩
  · rw [Lin.Map.cotuple_apply, ← Finset.sum_fn]
    exact sum_mem fun j k => Finset.le_sup (f := fun j => (a j).image (M j)) k (Lin.Map.mem_image.2 ⟨_, mem_pi.1 m j, rfl⟩)
  refine ⟨Function.uncurry (Pi.single j z), mem_pi.2 fun k => ?_, ?_⟩
  · show (Pi.single j z : J → _) k ∈ M k
    obtain rfl | n := eq_or_ne k j <;> simp [*]
  · rw [Lin.Map.cotuple_apply, ← Finset.sum_fn, Fintype.sum_eq_single j] <;> simp +contextual [← Pi.zero_def]

theorem gens_smul_le {I I' : K.Mod Unit} {M : K.Mod ι} {Z} (l : M ≲ lat R) (a : Lies S I) (b : Lies S I') (m : Lies Sᶜ M) (z : On Sᶜ Z) (w : I ≲ ball 0) :
    gens (I • M) (I' • M ⊔ sub Z) ≤ gens I I' * exc R Z := by
  have e : gens (I • (M ⊔ sub Z)) (I' • (M ⊔ sub Z)) = gens I I' * frk (M ⊔ sub Z) :=
    tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens I I').mul_const _).congr fun t => by
      rw [← twist_smul, ← sup_smul_eq, len_smul_left .., div_mul_eq_mul_div]
  have := gens_nonneg I I'
  grw [← span_lat R, ← l.span_le, ← fibreRank_sup_sub .., ← e, smul_sup_eq, smul_sup_eq, ← gens_anti (Z := I' • M ⊔ I' • sub Z) (W := I' • M ⊔ sub Z) _
    (by gcongr; simp), ← gens_sup (_ ⊔ _), sup_assoc, sup_of_le_right (a := I • sub Z) (le_sup_of_le_right (by simp)), gens_sup]

variable [SteinbergRankThree.Datum] {f : J → Bop K}

variable (ι) in
def wide (f : J → Bop K) : K.Map (J × ι) ι := .cotuple fun j => diag ι (Bop.val (f j))

theorem act_wide (M : J → K.Mod ι) : (wide ι f).act (.pi M) = Finset.univ.sup fun j => (diag ι (Bop.val (f j))).act (M j) := by
  simp [wide, Lin.Map.act, image_cotuple]

theorem on_wide (h : ∀ j, (f j).On S) : On S (wide ι f).graph := Class.HasMap.cotuple fun j => hasMap_diag (h j)

theorem on_ker_rowOf (h : ∀ j, (f j).On S) : On S (rowOf f).ker := by
  convert (On S).comap (f := .pull Prod.fst) ((On S).relPreimage (on_wide (ι := Unit) h) (On S).bot)
  ext x; simp [wide, ← Finset.sum_fn]

theorem le_preimage_wide (h : ∀ j, (f j).On Sᶜ) (o : On S R) : R.right J ⊔ (rowOf f).ker.left ι ≤ (wide ι f).preimage R := by
  refine sup_le (fun x m => ?_) fun x m => ?_ <;> rw [Lin.Map.mem_preimage, wide, Lin.Map.cotuple_apply, ← Finset.sum_fn]
  · exact sum_mem fun j _ => diag_mem ⟨S, o, h j⟩ (mem_right.1 m j)
  · convert zero_mem R; ext i; simpa [diag_apply] using congrFun (show rowOf f (x ⟨·, i⟩) = 0 by simpa using mem_left.1 m i) ()

theorem wide_lat (h : ∀ j, (f j).On Sᶜ) (o : On S R) : (wide ι f).act (.pi fun _ => lat R) = (Finset.univ.sup fun j => (f j).lattice) • lat R := by
  rw [act_wide, finsetSup_smul fun j _ => by have := (h j).lattice; sites]
  congr! 2 with j; exact diag_eq_smul (h j) (by simpa) (by simp)

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {𝒦 : Kernels Y} {ψ : 𝒦.Cell} {g m δ e ε t S₀ S₁ s μ d : ℝ} {r : Y.Pt → Bop K} {F : J → Y.Pt → Bop K}
  {N V : J → K.Mod (Fin (Y.dim (wt n t)))} {Q : K.Sub Unit} {A : Y.Pt → K.Sub Unit} {L : K.Mod Unit} {U X W : Set Site}

theorem matches_option (h : 𝒦.Matches g m δ ε t S₀ S₁ r F N V ψ) (a) :
    𝒦.Matches g m δ ε t S₀ S₁ r (Option.elim' a F) (Option.elim' ⊥ N) (Option.elim' ⊥ V) ψ := by
  have k (M : Option J → K.Mod (Fin (Y.dim (wt n t)))) (z : M none = ⊥) (y) : total (Option.elim' a F) M y = total F (M <| some ·) y := by
    simp [total, univ_option, Finset.insertNone, Function.comp_def, z]
  have e (M) := k (Option.elim' ⊥ M) rfl
  exact ⟨by simpa [k, e] using h.lower, by simpa [k, e] using h.upper, by simpa [e] using h.atom⟩

theorem row_bounds {I : K.Mod Unit} {M M' E E' : K.Mod ι} {Z} (w : I ≲ ball 0) (a : M ≲ lat R) (a' : M' ≲ lat R) (i : Lies U I) (m : Lies Uᶜ M) (z : On Uᶜ Z)
    (o : Lies Uᶜ E') (low : twist S₁ (lat R) ≤ E) (mid : E ≤ twist s E') (p : 0 ≤ δ) (bd : E ≲ ball 0) :
    gens ((I ⊔ ball s) • twist δ M) (M' ⊔ E ⊔ sub Z) ≤ gens (ball s) I * exc R Z + gap (twist S₁ (lat R) ⊔ sub Z) δ (I • M) M' ∧
      gens (twist (δ + δ) (M' ⊔ E)) ((I ⊔ ball s) • (twist δ M ⊔ E') ⊔ sub Z) ≤ gap (twist S₁ (lat R) ⊔ sub Z) δ M' (I • M) := by
  have w₁ := smul_within (I := I ⊔ ball s) (Y := twist δ M)
  have w₂ := smul_within (I := I) (Y := twist δ M)
  constructor
  · grw [gens_split _ (I • twist δ M)]
    refine add_le_add ?_ (by rw [gap, smul_twist]; exact gens_anti _ (by grw [low, sup_assoc]))
    grw [gens_anti _ (sup_le_sup_left le_sup_right _), gens_smul_le (R := R) (S := U) (by simpa) (by sites) i (by simpa) z (by within), sup_comm, gens_sup]
  have h₁ : E ≤ (I ⊔ ball s) • (twist δ M ⊔ E') := mid.trans (ball_smul s E' ▸ smul_le_smul_of_apart le_sup_right le_sup_right)
  have h₂ : twist δ (I • M) ≤ (I ⊔ ball s) • (twist δ M ⊔ E') := smul_twist δ I M ▸ smul_le_smul_of_apart le_sup_left le_sup_left
  rw [← gens_sup, Hom.map_sup, sup_assoc, sup_of_le_right (le_sup_of_le_left ((twist_le E (add_nonneg p p)).trans h₁)), gens_sup, gap, ← gens_twist δ (twist δ M'),
    twist_twist]
  refine gens_anti _ ?_
  simp only [Hom.map_sup, twist_sub, ← sup_assoc]
  exact sup_le_sup_right (sup_le h₂ ((twist_le _ p).trans (low.trans h₁))) _

theorem nonempty_row (h : 𝒦.Matches g m δ (e * e / 6) t S₀ (S₀ + 4 * b + δ + s) r F N V ψ) {Δ : K.Sub (Fin (Y.dim (wt n t)))} {Γ : K.Sub J}
    (pos : 0 < μ ∧ 0 < 𝒦.ν ψ ∧ 0 < g ∧ 0 < e ∧ 0 < rk Q ∧ e ≤ 1 ∧ μ ≤ e * rk Q ∧ 0 ≤ s ∧ 0 < d) (pδ : 0 ≤ δ)
    (sites : U.Countable ∧ W.Countable ∧ Disjoint U W ∧ On (U ∪ W)ᶜ Q ∧ Lies (U ∪ W)ᶜ L ∧ Y.sites ⊆ W ∧ On Y.sitesᶜ Γ)
    (lattices : ∀ j, N j ≲ Λ Y t ∧ V j ≲ Λ Y t ∧ Lies W (N j) ∧ Lies (U ∪ W) (V j)) (oF : ∀ y j, (F j y).On (W ∩ Y.sitesᶜ))
    (row : ∀ y, (Finset.univ.sup fun j => (F j y).lattice) ∈ Set.Icc (ball b) (ball (-b))) (unit : ∀ y, (r y).On U ∧ (r y).lattice ≤ ball (-s))
    (full : (Y.gauss.mean fun y => gens (ball s) (r y).lattice) ≤ e * e / 6) (root : L ≲ ball 0 ∧ span L = Q ∧ Balanced Y.gauss.mean Q A μ L d ε)
    (kernel : ∀ y, On (U ∪ W)ᶜ (A y) ∧ A y ≤ Q ∧ exc Q (A y) = μ) (support : ∃ X : Set Site, X.Countable ∧ ∀ y, On X (A y))
    (small : 0 < ε ∧ ε ≤ e)
    (fibre : ∀ y, exc (Y.frame _) (𝒦.Z y ψ t) = 𝒦.ν ψ ∧ Δ ≤ 𝒦.Z y ψ t ⊓ Q.pow _ ⊔ Y.frame _ ⊓ (A y).pow _) (le : Δ ≤ Y.frame _ ⊓ Q.pow _ ∧ Γ ≤ Q.pow J)
    (corank : Nat.card J * exc (Y.frame _ ⊓ Q.pow _) Δ - 𝒦.ν ψ * (rk Γ - 2 * Nat.card J * (ε * rk Q)) ≤ (1 + e) * 𝒦.ν ψ * rk Q)
    (relations : (Y.gauss.mean fun y => exc Γ ((rowOf (F · y)).ker ⊔ (A y).pow J)) ≤ e / 3 * (e * (e * μ))) :
    Nonempty (Row (Fin (Y.dim (wt n t))) J Y.gauss.mean Q A L (fun y => (r y).lattice ⊔ ball s) μ g (δ + δ) e d m) := by
  obtain ⟨cU, cW, dUW, oQ, oL, sW, oΓ⟩ := sites
  choose wN wV oN oV using lattices
  have oR := Y.on_frame (wt n t)
  have off (y j) := (oF y j).mono Set.inter_subset_right
  have oΦ (y) := on_wide (ι := Fin (Y.dim (wt n t))) fun j => (oF y j).mono Set.inter_subset_left
  obtain ⟨E, eE⟩ : ∃ E, E = Lin.Sub.pi fun _ : J => Λ Y t := ⟨_, rfl⟩
  have oE : Lies W E := eE ▸ (Lies W).pi fun _ => lies_lat.2 (On.mono oR sW)
  have wE : E ≲ ball 0 := by rw [eE, ← pi_ball]; exact .pi (by simp)
  have sE : span E = (Y.frame _).right J := by simp [eE]; rfl
  replace wN : .pi N ≲ E := eE ▸ .pi wN
  replace wV : .pi V ≲ E := eE ▸ .pi wV
  have tot (y) : total F ((r y).lattice • N ·) y = (r y).lattice • total F N y := by
    have o := (unit y).1.lattice
    rw [total, ← act_wide, ← smul_pi_eq fun j => Lies.apart o (oN j) dUW, RankTwoForms.Heights.Complete.act_smul _ _ _ (Lies.apart o ((Lies W).pi oN) dUW)
      (Lies.apart o (lies_sub.2 (oΦ y)) dUW), act_wide, total]
  obtain ⟨lower, upper, atom⟩ := h
  simp only [tot] at lower upper
  replace oN := (Lies W).pi oN
  have bd (y) : (wide _ (F · y)).act E ∈ Set.Icc (twist b (Λ Y t)) (twist (-b) (Λ Y t)) := by
    have a := (Lies.apart (lies_lat.2 oR) ((Lies _).finsetSup (s := .univ) fun j _ => (off y j).lattice) disjoint_compl_right).symm
    have c (x) := Lies.apart (lies_ball (ι := Unit) ∅ x) (lies_lat.2 oR) (by simp)
    rw [eE, wide_lat (off y) oR, ← ball_smul, ← ball_smul]; exact ⟨smul_le_left (row y).1 (c _) a, smul_le_left (row y).2 a (c _)⟩
  have oI (y) : Lies U ((r y).lattice ⊔ ball s) := (Lies U).sup (unit y).1.lattice (lies_ball ..)
  have comm (y) {M} (o : Lies W M) := RankTwoForms.Heights.Complete.act_smul (wide _ (F · y)) _ M (Lies.apart (oI y) o dUW) (Lies.apart (oI y) (lies_sub.2 (oΦ y)) dUW)
  have w (y) {M} (k : M ≲ E) : (wide _ (F · y)).act M ≲ Λ Y t := within_twist_iff.1 ((k.act _).trans_le (bd y).2)
  have o (y) {M} (k : Lies W M) : Lies Uᶜ ((wide _ (F · y)).act M) := Lies.compl (Lies.act k (oΦ y)) dUW
  have key (y) := row_bounds (S₁ := S₀ + 4 * b + δ + s) (s := s) (E := (wide _ (F · y)).act (twist (S₀ + 3 * b + δ + s) E)) (r y).lattice_within (w y wN) (w y wV)
    (unit y).1.lattice (o y oN) (On.compl (On.mono (𝒦.on y ψ t) sW) dUW) (o y (Lies.twist oE (S₀ + b + δ)))
    (by grw [act_twist, ← (bd y).1, twist_twist]; exact twist_le_twist (by linarith) le_rfl)
    (by simp only [act_twist]; nth_grw 1 [(bd y).2]; grw [← (bd y).1]; simp only [twist_twist]; exact twist_le_twist (by linarith) le_rfl) pδ
    ((w y (by simp)).trans (by simp))
  refine ⟨⟨U, W, 𝒦.ν ψ, s, ε, Y.frame _, Δ, (𝒦.Z · ψ t), Γ, fun y => (rowOf (F · y)).ker, fun y => wide _ (F · y), twist δ (.pi N), .pi V ⊔ twist (S₀ + 3 * b + δ + s) E,
    twist (S₀ + b + δ) E, pos, ⟨cU, cW, dUW, oQ, oL, Lies.twist oN _, (Lies _).sup ((Lies _).pi oV) (Lies.twist (Lies.inr oE) _)⟩,
    ⟨On.mono oR sW, by simpa, fun y => ⟨oΦ y, On.mono (𝒦.on ..) sW⟩⟩, ⟨_, sW, oR, oΓ, fun y => ⟨𝒦.on .., on_ker_rowOf (off y)⟩⟩,
    ⟨root.1, (within_twist_iff.2 (twist_within_iff.2 wN)).trans_le le_sup_right, (wV.trans wE).sup (by simpa)⟩,
    ⟨by rw [Hom.map_sup, span_twist, sup_of_le_right wV.span_le, sE], by simpa, (show _ ≲ twist _ E by simp).trans_le le_sup_right⟩, add_nonneg pδ pδ, root.2.1,
    kernel, support, fun y => ⟨oI y, le_sup_right, sup_le (unit y).2 (ball_le_ball (by linarith [pos.2.2.2.2.2.2.2.1]))⟩, root.2.2, small,
    fun y => ⟨?_, le_preimage_wide (off y) (𝒦.on ..)⟩, .of_forall fun y => ⟨(fibre y).1, 𝒦.le .., (fibre y).2⟩, le, corank, relations, ?_, ?_,
    atom.trans' (Weight.prob_mono _ (Set.ofPred_subset_ofPred.2 fun y => lt_of_le_of_lt ?_))⟩⟩
  · rw [← sE, ← span_act]; exact le_antisymm (by simpa using span.mono (bd y).2) (by simpa using span.mono (bd y).1)
  · have := Y.gauss.mean.mono fun y => (key y).1
    simp only [(fibre _).1] at this
    rw [Weight.map_add, Weight.mul_const] at this
    simp only [fun y => comm y (Lies.twist oN δ)]
    simp only [act_twist, act_sup, act_wide] at this ⊢
    exact this.trans ((add_le_add (mul_le_mul_of_nonneg_right full pos.2.1.le) lower).trans_eq (by ring))
  · have := Y.gauss.mean.mono fun y => (key y).2
    simp only [fun y => comm y ((Lies W).sup (Lies.twist oN δ) (Lies.twist oE (S₀ + b + δ)))]
    simp only [act_twist, act_sup, act_wide] at this ⊢
    exact this.trans (upper.trans (by nlinarith only [mul_nonneg (mul_self_nonneg e) pos.2.1.le]))
  rw [← gens_twist δ, act_twist, act_wide]
  exact gens_anti _ (by grw [act_twist, (bd y).2, Kernels.twist_deep, twist_twist]; exact Kernels.deep_mono (by linarith))

end SteinbergForms.Pure
