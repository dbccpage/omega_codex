import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Fibre
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LeadingTerms
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.Weights.DominatedConvergence
import Gln.GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P Q ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {A : P → K.Sub ι} {c : ℝ}

theorem ValuedField.tendsto_len_map_inf_ball (M : K.Mod ι) (f : Mat ι κ) {U : K.Mod κ} (v : U ≲ (M ⊓ ball 0).map f) :
    Tendsto (fun t => len U ((M ⊓ ball t).map f)) atBot (𝓝 (len U (M.map f))) := by
  obtain ⟨c, p, v⟩ := v.exists_pos
  set G := M ⊓ U.comap f
  have T : Tendsto (fun t => gens G (ball t)) atBot (𝓝 0) := by
    have e (t) : gens (twist (-t) G) (ball 0) = gens G (ball t) := by simpa using gens_twist (-t) G (ball t)
    simpa [rkLead, e, excess_of_ge₂, freeRk] using ((tendsto_rkLead_atTop G (ball 0)).comp tendsto_neg_atBot_atTop).const_sub (freeRk G)
  rw [← tendsto_sub_nhds_zero_iff]
  suffices h : ∀ᶠ t in atBot, len U ((M ⊓ ball t).map f) - len U (M.map f) ∈ Set.Icc 0 (c * gens G (ball t)) from
    squeeze_zero' (h.mono fun _ => And.left) (h.mono fun _ => And.right) (by simpa using T.const_mul c)
  filter_upwards [eventually_le_atBot 0] with t q
  have v : twist c U ≤ (M ⊓ ball t).map f := by grw [v]; gcongr
  have u : G.map f ≲ (M ⊓ ball t).map f := (map_le_iff.2 inf_le_right).trans_within ⟨c, v⟩
  rw [len_eq_of_le_right U (show (M ⊓ ball t).map f ≤ M.map f by gcongr; simp) ⟨c, v⟩, add_sub_cancel_left, inf_comm U, ← Lin.Sub.map_inf_comap, len_map _ _ _ u]
  refine ⟨len_nonneg .., (len_mono_right G (sup_le ?_ ?_)).trans ((len_inf_sup_twist G (ball t) p.le).trans_le (len_sup_twist_le _ _ p.le))⟩
  · rw [← map_le_iff, inf_comm]; gcongr; exact inf_le_left
  · grw [← v, ← Hom.map_comap]; exact (twist c).mono inf_le_right

private theorem relImage_sup_eq {L : Lin} (R : L.Sub (ι ⊕ κ)) (X : L.Sub ι) (Y : L.Sub κ) :
    R.relImage X ⊔ Y = (X.map .inl ⊔ (R ⊔ Y.map .inr)).comap .inr := by
  ext y; simp only [Lin.Sub.mem_sup, mem_relImage, Lin.Sub.mem_comap, Lin.Sub.mem_map, exists_exists_and_eq_and]
  constructor
  · rintro ⟨a, ⟨x, m, r⟩, b, n, rfl⟩
    exact ⟨-x, neg_mem m, _, ⟨Sum.elim x a, r, b, n, rfl⟩, by ext (i | i) <;> simp⟩
  · rintro ⟨x, m, _, ⟨a, r, b, n, rfl⟩, e⟩
    refine ⟨y - b, ⟨-x, neg_mem m, show Sum.elim _ _ ∈ R from ?_⟩, b, n, by simp⟩
    convert r; ext i; have := congrFun e i; cases i <;> simp at this ⊢ <;> grind

namespace Weight

variable {w v : Weight P}

def SteadyUnderRelations (w : Weight P) (A : P → K.Sub ι) : Prop := ∀ ⦃κ : Type⦄ [Finite κ] (R : K.Sub (ι ⊕ κ)), w.Steady fun z => R.relImage (A z)

theorem Steady.of_le (h : w.Steady A) {p : 0 ≤ c} (l : v ≤ w.scale c p) : v.Steady A := by
  simp only [steady_iff, ← tendsto_sub_nhds_zero_iff (x := share ..)] at h ⊢
  refine fun X => squeeze_zero' ?_ ?_ (mul_zero c ▸ (h X).const_mul c) <;> refine eventually_nhdsWithin_of_forall fun θ (q : 0 < θ) => ?_
  · exact sub_nonneg.2 (v.share_red_le_excMod θ A X)
  · simpa [share, mul_sub] using l _ ((bdd_excMod θ _ _).sub (.exc _ _)) fun z => sub_nonneg.2 (red_le_excMod X (A z) q)

theorem Steady.of_near (h : ∀ ε > 0, ∃ A' : P → K.Sub ι, w.Steady A' ∧ (w fun z => dist (A z) (A' z)) ≤ ε) : w.Steady A := fun X =>
  le_of_forall_pos_le_add fun ε p => by
    obtain ⟨A', s, d⟩ := h _ (half_pos p)
    have k {L : Lin} [Ranked L] (x : Spec K L) : |w.share (fun z => x (A z)) (x X) - w.share (fun z => x (A' z)) (x X)| ≤ ε / 2 :=
      (w.abs_share_sub_le_kernel ..).trans ((w.mono fun z => x.dist_le (A z) (A' z)).trans d)
    have : w.limShare A X - ε / 2 ≤ w.limShare A' X := w.le_limShare fun θ q => by
      grw [w.limShare_le θ A X, w.mean_excMod θ A X, w.mean_excMod θ A' X]; exact sub_le_comm.1 (le_of_abs_le (k (redMod θ).toSpec))
    linarith [s X, (_root_.abs_le.1 (k red.toSpec)).1]

protected theorem Steady.perm (h : w.Steady A) (g) : w.Steady fun z => perm g (A z) := fun X => by
  obtain ⟨X, rfl⟩ : ∃ Y, perm g Y = X := ⟨perm g⁻¹ X, by simp⟩
  simpa [limShare] using h X

theorem steady_map {e : Q → P} {w : Weight Q} : (w.map e).Steady A ↔ w.Steady fun z => A (e z) := .rfl

theorem allSteady_map {e : Q → P} {w : Weight Q} : (w.map e).SteadyUnderRelations A ↔ w.SteadyUnderRelations fun z => A (e z) := .rfl

namespace SteadyUnderRelations

theorem of_near (h : ∀ ε > 0, ∃ A' : P → K.Sub ι, w.SteadyUnderRelations A' ∧ (w fun z => dist (A z) (A' z)) ≤ ε) : w.SteadyUnderRelations A := fun _ _ R =>
  .of_near fun ε p => (h ε p).elim fun A' h => ⟨_, h.1 R, (w.mono fun z => by simpa using dist_relImage R R (A z) (A' z)).trans h.2⟩

variable (h : w.SteadyUnderRelations A)
include h

theorem steady : w.Steady A := by simpa only [relImage_relOfMat, Lin.Sub.map_one] using @h ι _ (relOfMat (1 : Mat ι ι))

protected theorem relImage (R : K.Sub (ι ⊕ κ)) : w.SteadyUnderRelations fun z => R.relImage (A z) := fun _ _ S => by simpa using h (S.relComp R)

protected theorem map (f : Mat ι κ) : w.SteadyUnderRelations fun z => (A z).map f := by simpa using h.relImage (relOfMat f)

theorem inf_comap (C : K.Sub κ) (f : Mat κ ι) : w.SteadyUnderRelations fun z => C ⊓ (A z).comap f := by
  have e (X : K.Sub ι) : (C.comap .snd ⊓ (relOfMat f).relSymm).relImage X = C ⊓ X.comap f := by
    rw [Lin.Sub.relImage, inf_comm (C.comap _), ← inf_assoc, Lin.Sub.map_inf_comap, ← Lin.Sub.relImage, inf_comm]; simp
  simpa only [e] using h.relImage (C.comap .snd ⊓ (relOfMat f).relSymm)

protected theorem comap (f : Mat κ ι) : w.SteadyUnderRelations fun z => (A z).comap f := by simpa using h.inf_comap ⊤ f

protected theorem inf (C : K.Sub ι) : w.SteadyUnderRelations fun z => C ⊓ A z := by simpa using h.inf_comap C 1

protected theorem prod (C : K.Sub κ) : w.SteadyUnderRelations fun z => C.prod (A z) := by simpa only [Lin.Sub.prod] using h.inf_comap (C.comap .fst) .snd

protected theorem sup (C : K.Sub ι) : w.SteadyUnderRelations fun z => C ⊔ A z := by
  simpa only [map_copair_prod, Lin.Sub.map_one] using SteadyUnderRelations.map (SteadyUnderRelations.prod h C) (Mat.copair (1 : Mat ι ι) (1 : Mat ι ι))

protected theorem perm (g) : w.SteadyUnderRelations fun z => perm g (A z) := fun _ _ R => by simpa using (h (perm g⁻¹ R)).perm g

theorem of_le {p : 0 ≤ c} (l : v ≤ w.scale c p) : v.SteadyUnderRelations A := fun _ _ R => (h R).of_le l

theorem restrict (s : Set P) : (w.restrict s).SteadyUnderRelations A := h.of_le (p := zero_le_one) fun f b p => by simpa using w.restrict_le s f b p

end SteadyUnderRelations

namespace IsSigma

variable {𝓢 : (P → ℝ) → Prop} (σ : w.IsSigma 𝓢)
  (h : ∀ {κ μ : Type} [Finite κ] [Finite μ] (C : K.Sub κ) (f : Mat (ι ⊕ κ) μ), ∀ θ > 0, 𝓢 fun z => test θ f ((A z).prod C))
include σ h

theorem len_mem (g : Mat ι μ) (U V : K.Mod μ) (b : U ≲ ball 0) (v : U ≲ V) : 𝓢 fun z => len U ((ValuedField.sub (A z)).map g ⊔ V) := by
  have one (W : K.Mod μ) {t s} (i : W ≤ ball t) (o : t < s) : 𝓢 fun z => len ((twist t (lat (A z))).map g ⊔ W) (ball s) := by
    obtain ⟨R, e⟩ := exists_image (twist (-t) W)
    have e : (lat R).map .snd = twist (-t) W := by
      rw [← inf_of_le_left (show twist (-t) W ≤ ball 0 by simpa [twist_le_iff]), ← e, lat, ← ball_prod]; ext; simp [-ball_prod, Lin.Sub.relImage]; grind
    convert σ.const_mul (s - t) (h R (g.copair .snd) _ (sub_pos.2 o)) using 2 with z
    rw [mul_test _ _ (sub_pos.2 o), lat_prod, map_copair_prod, e, ← len_twist t (_ ⊔ twist _ W) _]
    simp
  have lim {f : ℝ → P → ℝ} {g} {F : Filter ℝ} [F.NeBot] [F.IsCountablyGenerated] (t : ∀ z, Tendsto (f · z) F (𝓝 (g z)))
      (m : ∀ᶠ s in F, 𝓢 (f s) ∧ ∀ z, |f s z| ≤ len U V) : 𝓢 g := by
    obtain ⟨u, l, m⟩ := exists_seq_forall_of_frequently m.frequently
    exact (σ.lim (fun n => (m n).1) (fun n => (m n).2) fun z => (t z).comp l).1
  have bd {t} (i : U ≤ ball t) {Z} (l : V ⊓ ball t ≤ Z) : |len U Z| ≤ len U V := by
    grw [abs_of_nonneg (len_nonneg ..), len_mono_right U l, len_inf_of_le i]
  obtain ⟨r, i⟩ := within_ball_iff.1 b
  refine lim (F := atBot) (f := fun t z => len U ((twist t (lat (A z))).map g ⊔ V ⊓ ball t)) (fun z => ?_) ((eventually_le_atBot r).mono fun t o => ?_)
  · have e (t) : ((ValuedField.sub (A z)).prod V ⊓ ball t).map (g.copair 1) = (twist t (lat (A z))).map g ⊔ V ⊓ ball t := by
      rw [← ball_prod, ← Lin.Sub.prod_inf, map_copair_prod, twist_lat, Lin.Sub.map_one]
    simpa only [e, map_copair_prod, Lin.Sub.map_one] using
      tendsto_len_map_inf_ball ((ValuedField.sub (A z)).prod V) (g.copair 1) (U := U) (by rw [e]; within)
  have i := i.trans (ball_le_ball o)
  refine ⟨lim (fun z => tendsto_len_sup_ball U _) ((eventually_gt_atTop t).mono fun s o => ⟨?_, fun z => bd i (le_sup_of_le_left le_sup_right)⟩),
    fun z => bd i le_sup_right⟩
  convert σ.add (one (U ⊔ V ⊓ ball t) (sup_le i inf_le_right) o) (σ.const_mul (-1) (one (V ⊓ ball t) inf_le_right o)) using 2 with z
  rw [sup_left_comm _ U, len_sup_eq U _ (ball s)]; ring

theorem allSteady : w.SteadyUnderRelations A := fun κ _ R X => by
  obtain ⟨θ, t, p⟩ := exists_seq_forall_of_frequently (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0)).frequently
  refine (tendsto_nhds_unique ((w.tendsto_limShare _ X).comp t) (σ.lim (C := rk X) (fun n => ?_) (fun n z => ?_) fun z => (tendsto_excMod_zero _ _).comp t).2).le
  · convert σ.const_mul (θ n)⁻¹ (σ.len_mem h .inl ((lat X).map .inr) (ValuedField.sub R ⊔ (ball (θ n)).map .inr) (by within) (by within)) using 2 with z
    rw [len_map _ _ _, inv_mul_eq_div, Function.comp_apply, excMod, Hom.map_relImage, relImage_sup_eq]
  · exact (abs_of_nonneg (excMod_nonneg _ _ (p n).le)).trans_le (excMod_le_rk _ _ (p n))

end IsSigma
end Weight
end RankTwoForms
