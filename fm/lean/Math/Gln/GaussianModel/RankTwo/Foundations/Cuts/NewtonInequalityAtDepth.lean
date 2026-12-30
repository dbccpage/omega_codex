import Gln.GaussianModel.RankTwo.Foundations.Cuts.LatticeCuts
import Gln.GaussianModel.RankTwo.Foundations.Cuts.FromRelations
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Finset
variable {K : Lin} [Tensor K] [ValuedField K] {α : Type*} [Countable α] {P : Type} {S T : Set Site} {g : α → Perm Site} {w : Weight P}
  {N M E Q : K.Sub Unit} {J Y C : K.Mod Unit} {θ Λ v x r : ℝ}

theorem Spare.newton_lenHull {B B' : P → K.Mod Unit} (h : Spare S T g) (cS : S.Countable) (cT : T.Countable) (m : On T M) (j : Lies (S ∪ T) J) (y : Lies S Y)
    (b : ∀ z, Lies S (B z)) (b' : ∀ z, Lies (S ∪ T) (B' z)) (le : J ≤ Y ⊓ sub M) (p : 0 < rk M)
    (price : ∀ L ≤ Y, Lies Tᶜ L → w.lenShare B' (L ⊓ sub M) ≤ v * w.lenShare B L) (s : Finset α) (Λ Λ' : ℝ) (u : Y ≲ᵤ B := by within_all)
    (u' : Y ⊓ sub M ≲ᵤ B' := by within_all) (l : 0 ≤ Λ := by positivity) (l' : 0 ≤ Λ' := by positivity) :
    w.lenHull Λ (cut g J s Y) B + #s / rk M * w.lenHull Λ' (cut g J s Y ⊓ sub M) B' ≤
      rk M ^ #s * (w.lenHull (Λ + #s / rk M * v * Λ') Y B + #s / rk M * Λ' * w.lenShare B' J) := by
  rw [← div_le_iff₀' (by positivity), ← sub_le_iff_le_add]
  refine w.le_lenHull fun L₀ i₀ v₀ => ?_
  obtain ⟨L, S', big, h, o, i, near, e, e'⟩ : ∃ L S', S ⊆ S' ∧ Spare S' T g ∧ Lies S' L ∧ L ≤ Y ∧ Y ≲ L ∧ len Y L₀ = len Y L ∧ w.lenShare B L₀ = w.lenShare B L := by
    obtain ⟨U, cU, d, o⟩ := exists_lies_union S L₀
    obtain ⟨k, fix, d⟩ := exists_copy cS cU (cT.union (Set.countable_iUnion fun a => cT.image (g a))) d
    simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
    refine ⟨move k L₀, _, Set.subset_union_left, h.of_disjoint (h.disjoint.union_left d.1.symm) fun a => (h.shared a).union_left (d.2 a).symm, Lies.copy o fix, ?_⟩
    rw [← w.lenShare_move k B L₀, ← len_move k Y L₀, ← move_le_move_iff (g := k) (Y := L₀), ← move_within_iff (g := k) (Z := L₀)] at *
    simpa only [Lies.fixed y fix, Lies.fixed (b _) fix, and_true] using And.intro i₀ v₀
  have ⟨_, jm⟩ := le_inf_iff.1 le
  have n := h.newton_len m (Lies.mono j (by gcongr)) (Lies.mono y big) o jm p s near
  have share {X D : K.Mod Unit} {B : P → K.Mod Unit} (x : Lies (S' ∪ T) X) (b : ∀ z, Lies (S' ∪ T) (B z)) (u : X ≲ᵤ B) (i : D ≤ cut g J s Y) (k : D ≤ X) :
      w.lenShare B D ≤ rk M ^ #s * w.lenShare B X := by
    have d a := ((h.shared a).union_left (h.apart a)).symm
    refine (w.lenShare_mono (Y := cut g (sub M) s X) (fun _ => le_rfl) (le_cut_iff.2 ⟨k, fun a r => i.trans ((cut_le_act r).trans (Lax.mono _ jm))⟩)
      (u.of_within cut_within)).trans_eq ?_
    simp only [Weight.lenShare, ← w.const_mul]
    exact w.congr fun z => len_cut_source h.toCopies m (fun a _ => Lies.compl x (d a)) (fun a _ => Lies.compl (b z) (d a)) (u.within z)
  have c : cut g J s Y ≤ Y := cut_le
  have a₁ := share (Lies.inl o) (fun z => Lies.inl (Lies.mono (b z) big)) (by within_all) inf_le_left inf_le_right
  have v' : J ⊔ L ⊓ sub M ≲ᵤ B' := u'.of_within (by within [sup_le le (inf_le_inf_right (sub M) i)])
  have a₂ := share (D := cut g J s Y ⊓ sub M ⊓ (J ⊔ L)) (by sites) (fun z => Lies.mono (b' z) (by gcongr)) v' (by simp [inf_assoc])
    (by rw [← sup_inf_assoc_of_le _ jm, inf_comm]; gcongr; exact inf_le_right)
  have c' := inf_le_inf_right (sub M) c
  rw [sub_le_iff_le_add, div_le_iff₀' (by positivity), e, e']
  linear_combination n + w.lenHull_le_inf Λ (cut g J s Y) B L + Λ * a₁ +
    #s / rk M * (w.lenHull_le_inf Λ' (cut g J s Y ⊓ sub M) B' (J ⊔ L) + Λ' * (a₂ + rk M ^ #s * (w.lenShare_sup_le B' J (L ⊓ sub M) v' +
      price L i (Lies.compl o h.disjoint.symm))))

private theorem pow_unit {L : Lin} (Q : L.Sub Unit) : Q.pow Unit = Q := by ext; simp

theorem len_inf_target {A B : K.Sub Unit} (θ : ℝ) (l : Y ≤ lat N) (y : Lies S Y) (n : On S N) (a : On S A) (e : On Sᶜ E) (b : On Sᶜ B) :
    len (Y ⊓ sub E) (twist θ (lat (N ⊓ E)) ⊔ sub (A ⊔ B)) = len Y (twist θ (lat N) ⊔ sub A) * exc E B := by
  have k := len_smul_target_right a b (lat E) Y (twist θ (lat N))
  rwa [smul_twist, lat_smul (Y := Y), lat_smul_lat, pow_unit, pow_unit, pow_unit, span_lat, mul_comm] at k

variable {A B : P → K.Sub Unit} [HasLim A] [HasLim B]

omit [HasLim A] in
theorem Samp.RankLE.lenShare_inf_le (k : (sampledSystem₂ E B).RankLE w r) (θ : ℝ) (l : Y ≤ lat N) (y : Lies S Y) (n : On S N) (a : ∀ z, On S (A z)) (e : On Sᶜ E)
    (b : ∀ z, On Sᶜ (B z)) :
    w.lenShare (vanish (lat (N ⊓ E)) (fun z => A z ⊔ B z) fun _ => θ) (Y ⊓ ValuedField.sub E) ≤ r * w.lenShare (vanish (lat N) A fun _ => θ) Y := by
  simpa only [Weight.lenShare, vanish, len_inf_target θ l y n (a _) e (b _), Samp.rank_sampledSystem, mul_comm r] using
    k.mean_mul_le (fun _ => len_nonneg ..) (bdd_len Y (vanish (lat N) A fun _ => θ))

theorem Samp.RankLE.mul_hullAt_le (kx : (sampledSystem₂ N A).RankLE w x) (k : (sampledSystem₂ E B).RankLE w r) (le : C ≤ lat (N ⊓ Q)) (c : Lies Sᶜ C) (n : On Sᶜ N) (a : ∀ z, On Sᶜ (A z))
    (q : On Sᶜ Q) (e : On S E) (b : ∀ z, On S (B z)) (i : Indep N Q) (i' : ∀ z, Indep (A z) Q) (p : 0 < θ) (l : 0 ≤ Λ) (x0 : 0 ≤ x) (r0 : 0 ≤ r) :
    rk Q * x * w.hullAt θ Λ (lat E) B ≤ w.lenHull Λ (C ⊓ ValuedField.sub E) (vanish (lat (N ⊓ E)) (fun z => A z ⊔ B z) fun _ => θ) / θ +
      Λ * ((rk Q * x * w.mass - w.shareAt θ (lat N) A C) * r) := by
  have spec {X : K.Mod Unit} {N A : K.Sub Unit} (l : X ≤ ValuedField.sub Q) (n : Indep N Q) (a : Indep A Q) :
      X ⊓ (twist θ (lat (N ⊓ Q)) ⊔ ValuedField.sub A) = X ⊓ (twist θ (lat N) ⊔ ValuedField.sub A) := by
    refine le_antisymm (by gcongr; exact inf_le_left) (le_inf inf_le_left ?_)
    grw [l, ← lat_mul (by sites), mul_sup_eq (by sites) (by sites), mul_twist, lat_mul_lat n.symm, inf_comm Q, mul_sub_eq]; gcongr; exact inf_le_right
  have cq : C ≤ ValuedField.sub Q := le.trans (by simp)
  have := rk_nonneg Q
  have h := w.mul_hullAt_le_of_le b a (rk Q * x) θ Λ (Z := C) (N := lat (N ⊓ Q)) (by within) (lat E)
  have len z : len (lat (N ⊓ Q)) (C ⊔ vanish (lat (N ⊓ Q)) A (fun _ => θ) z) = θ * (rk Q * exc N (A z)) - len C (vanish (lat N) A (fun _ => θ) z) := by
    rw [eq_sub_iff_add_eq, vanish, vanish, ← len_congr_right (spec cq i (i' z)), ← len_eq_of_le_left le _, ← excess_inf_indep i (i' z), ← lat_sup_sub,
      ← len_twist_eq_fibreRank _ p.le, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right]
  have cn : C ≤ lat N := le.trans (by simp)
  have := bdd_len C (vanish (lat N) A fun _ => θ)
  refine h.trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left ?_ l))
  · rw [← mul_eq_smul, ← mul_eq_smul, mul_lat (I := C), lat_mul_lat, inf_right_comm N]
    refine congrArg (· / θ) (w.lenHull_congr fun z => ?_)
    simp only [vanish, pow_unit, sup_comm (B z)]; exact spec (inf_le_left.trans cq) (by sites) (by sites [i' z, b z])
  simp only [span_lat, ← Samp.rank_sampledSystem E B]
  refine (k.mean_mul_le (fun z => add_nonneg (posPart_nonneg _) (div_nonneg (len_nonneg ..) p.le)) (by simp only [len]; fun_prop)).trans
    (mul_le_mul_of_nonneg_right ?_ r0)
  simp only [len, excess_inf_indep i (i' _)]
  refine (w.mono (g := fun z => rk Q * x + rk Q * ((sampledSystem₂ N A).rank z - x)⁺ - ValuedField.len C (vanish (lat N) A (fun _ => θ) z) / θ) fun z => ?_).trans_eq ?_
  · rw [sub_div, mul_div_cancel_left₀ _ p.ne', ← le_sub_iff_add_le, Samp.rank_sampledSystem]
    exact max_le (by linear_combination rk Q * posPart_nonneg (exc N (A z) - x)) (by linear_combination rk Q * le_posPart (exc N (A z) - x))
  · rw [w.map_sub, w.map_add, w.const, w.const_mul, w.div_const, show (w fun z => ((sampledSystem₂ N A).rank z - x)⁺) = 0 from kx, Weight.shareAt, Weight.lenShare]; ring

theorem Spare.newton_hullAt {Z : Samp K P} (h : Spare S T g) (cS : S.Countable) (cT : T.Countable) (n : On S N) (a : ∀ z, On S (A z)) (m : On T M)
    (b : ∀ z, On T (B z)) (j : Lies (S ∪ T) J) (le : J ≤ lat (N ⊓ M)) (p : 0 < rk M) (kx : (sampledSystem₂ N A).RankLE w x) (kv : (sampledSystem₂ M B).RankLE w v)
    (kz : Z.RankLE w r) (s : Finset α) (θ Λ Λ' : ℝ) (θ0 : 0 < θ := by positivity) (l : 0 ≤ Λ := by positivity) (l' : 0 ≤ Λ' := by positivity)
    (x0 : 0 ≤ x := by positivity) (v0 : 0 ≤ v := by positivity) (r0 : 0 ≤ r := by positivity) :
    x * (Z.hullAt w θ Λ + #s / rk M * (Z * sampledSystem₂ M B).hullAt w θ Λ') ≤ (sampledSystem₂ N A * Z).hullAt w θ (Λ + #s / rk M * v * Λ') +
      r * ((Λ + #s / rk M * v * Λ') * (x * w.mass - w.shareAt θ (lat N) A (cut g J s (lat N)) / rk M ^ #s) +
        #s / rk M * Λ' * w.shareAt θ (lat (N ⊓ M)) (fun z => A z ⊔ B z) J) := by
  obtain ⟨G, cG, dS, dT, big⟩ : ∃ G : Set Site, G.Countable ∧ Disjoint S G ∧ Disjoint T G ∧ ∀ a, g a '' T ⊆ G :=
    ⟨_, Set.countable_iUnion fun a => cT.image (g a), Set.disjoint_iUnion_right.2 h.shared, Set.disjoint_iUnion_right.2 h.apart, Set.subset_iUnion _⟩
  obtain ⟨E, F, U, cU, d, e, f, -, rfl⟩ := Z.exists_off (cS.union (cT.union cG))
  have := HasLim.of_on cU f; have := h.disjoint
  have jm : J ≤ sub M := le.trans (by simp)
  have h' : Spare (S ∪ U) T g := h.of_disjoint (by sites) fun a => Disjoint.mono_right (big a) (by sites)
  have q : On G (cut g M s ⊤) := Class.cut _ (Class.top _) fun a _ => On.mono (On.image m _) (big a)
  have c : Lies (S ∪ G) (cut g J s (lat N)) := lies_cut h.toCopies j (by sites) (by simp) fun a _ => (big a).trans (by simp)
  have i : cut g J s (lat N) ≤ lat (N ⊓ cut g M s ⊤) := by rw [inf_comm, ← cut_inf, top_inf_eq, lat_cut]; gcongr
  have size : rk (cut g M s ⊤) = rk M ^ #s := by simpa using excess_cut_source (s := s) (Y := ⊤) (R := ⊥) h.toCopies m (by simp) (by simp)
  have eq : cut g (J ⊓ sub E) s (lat (N ⊓ E)) = cut g J s (lat N) ⊓ sub E := by
    ext; simp only [← lat_inf_sub, mem_cut, Moves.act_eq_move, Hom.map_inf, move_sub, On.fixed (On.inr e) (h'.fix _), Lin.Sub.mem_inf]; grind only
  have key := h'.newton_lenHull (w := w) (v := v) (J := J ⊓ sub E) (Y := lat (N ⊓ E)) (B := vanish (lat (N ⊓ E)) (fun z => A z ⊔ F z) fun _ => θ)
    (B' := vanish (lat (N ⊓ E ⊓ M)) (fun z => A z ⊔ F z ⊔ B z) fun _ => θ) (cS.union cU) cT m (by sites) (by sites)
    (fun z => by simp only [vanish]; sites [a z, f z]) (fun z => by simp only [vanish]; sites [a z, f z, b z])
    (by grw [le, lat_inf_sub, lat_inf_sub, inf_right_comm]) p
    (fun L i o => kv.lenShare_inf_le θ i o (by sites) (fun z => by sites [a z, f z]) (by simpa) (by simpa)) s Λ Λ' (by within_all) (by rw [lat_inf_sub]; within_all)
  rw [eq] at key
  generalize cut g J s (lat N) = C, cut g M s ⊤ = Q at *
  clear big h h' eq
  have a₁ := kx.mul_hullAt_le kz i (by sites) (by sites) (fun z => by sites [a z]) (by sites) e f (by sites) (fun z => by sites [a z]) θ0 l x0 r0
  have kw := kz.mul kv
  rw [sampled_mul_of_disjoint (by sites) e f m b] at kw ⊢
  have a₂ := kx.mul_hullAt_le (S := U ∪ T) kw i (by sites) (by sites) (fun z => by sites [a z]) (by sites) (by sites) (fun z => by sites [f z, b z]) (by sites)
    (fun z => by sites [a z]) θ0 l' x0 (by positivity)
  have a₃ := kz.lenShare_inf_le (A := fun z => A z ⊔ B z) θ le j (by sites) (fun z => by sites [a z, b z]) (by sites) fun z => by sites [f z]
  simp only [← inf_assoc N, ← sup_assoc, Hom.map_inf sub, ← inf_assoc C, size, inf_right_comm N M, sup_right_comm _ (B _)] at a₁ a₂ a₃
  rw [sampled_mul_of_disjoint (by sites) n a e f]
  refine le_of_mul_le_mul_left ?_ (pow_pos p #s)
  simp only [Samp.hullAt_sampled, Weight.hullAt, Weight.shareAt] at a₁ a₂ ⊢
  linear_combination key / θ + a₁ + #s / rk M * (a₂ + rk M ^ #s * Λ' / θ * a₃) +
    r * (Λ + #s / rk M * v * Λ') * w.lenShare (vanish (lat N) A fun _ => θ) C / θ * mul_inv_cancel₀ (pow_pos p #s).ne'

end RankTwoForms
