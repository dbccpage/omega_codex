import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Limits.MatrixPointLimits
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Submodules

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Equiv

variable {F E : Lin} [Tensor F] [Tensor E] {k : SubField F} {e : Maass.PPoint k E} {R S : Set Site} {N A : F.Sub Unit} {r s η : ℝ}

variable (E) in
theorem exists_room (c : S.Countable) : ∃ U : Set Site, U.Countable ∧ ∀ C : E.Sub Unit, ∃ g : Perm Site, (∀ s ∈ S, g s = s) ∧ On U (perm g C) := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  refine ⟨_, c.union (Set.countable_range u), fun C => ?_⟩
  obtain ⟨T, t, d, o⟩ := exists_on_union S C
  obtain ⟨n, i⟩ := Set.countable_iff_exists_injOn.1 t
  obtain ⟨f, h⟩ := Site.exists_extend t (inj.comp_injOn i)
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ c t 1 f d (by simp; grind)
  exact ⟨g, a, On.mono (On.copy o a) (by grind)⟩

variable [ValuedField E] {M : E.Mod Unit}

def Nearly (x : MatrixValuedPoint e R) (η : ℝ) (N A : F.Sub Unit) (M : E.Mod Unit) : Prop :=
  ∃ C, On Rᶜ C ∧ rk C ≤ exc N A + η ∧ gens M (M ⊓ sub C ⊔ sub (x A)) ≤ η

theorem Stable.nearly {x : MatrixValuedPoint e R} (h : x.Stable η N A M) (l : η ≤ s) : x.Nearly s N A M :=
  let ⟨C, o, r, g⟩ := h
  ⟨C, o, le_add_of_le_of_nonneg r ((gens_nonneg ..).trans (g.trans l)), g.trans l⟩

theorem Nearly.of_near {x : MatrixValuedPoint e R} {Y} (h : x.Nearly η ⊤ Y (ball 0)) (a : On Rᶜ A) (y : On Rᶜ Y) (d : dist A Y ≤ η)
    (u : |rk (x A) - rk A| ≤ η) (v : |rk (x (Y ⊔ A)) - rk (Y ⊔ A)| ≤ η) : x.Nearly (4 * η) ⊤ A (ball 0) := by
  obtain ⟨C, o, r, g⟩ := h
  have le {X} (o : On Rᶜ X) (l : X ≤ Y ⊔ A) : red (x X) ≤ red (x (Y ⊔ A)) :=
    red.mono (by simpa using x.le_comap (f := 1) o (Class.sup _ y a) (by simpa))
  have eq (X : E.Sub Unit) : gens (ball 0) (ball 0 ⊓ sub C ⊔ sub X) = 1 - rk (red C ⊔ red X) := by simp [fib_sup, inf_comm (ball 0)]
  have := excess_le_dist₂ A Y
  have := dist_comm A Y ▸ excess_le_dist₂ Y A
  refine ⟨C, o, by linarith [excess_triangle₄ ⊤ A Y, exc_nonneg A Y], ?_⟩
  rw [eq] at g ⊢
  have h₁ := rk_sup_add_inf (red C ⊔ red (x A)) (red (x (Y ⊔ A)))
  have h₂ := rk_mono (sup_le_sup (le_sup_left : red C ≤ red C ⊔ red (x A)) (le y le_sup_left))
  have h₃ := rk_mono (le_inf (le_sup_right : _ ≤ red C ⊔ red (x A)) (le a le_sup_right))
  rw [red.rk_eq] at h₁ h₃
  have : exc Y A = rk (Y ⊔ A) - rk A := by simp [exc]
  linarith [(abs_le.1 u).1, (abs_le.1 v).2]

theorem len_le_gens (l : M ≤ ball 0) (C X : E.Sub Unit) (p : 0 < s) : len M (M ⊓ sub C ⊔ lat X ⊔ ball s) ≤ s * gens M (M ⊓ sub C ⊔ sub X) := by
  refine le_trans ?_ (len_sup_twist_le _ _ p.le)
  rw [← len_inf_sup_twist _ _ p.le, sup_inf_assoc_of_le _ inf_le_left]
  exact len_mono_right _ (sup_le_sup (sup_le_sup_left (inf_le_inf_left _ l) _) (by grw [l]; simp))

variable {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (V : ValuedPow 𝒰 1 E) (c : R.Countable) (x : I → MatrixValuedPoint e R)

abbrev power : MatrixValuedPoint (e.push (V.diag one_pos)) R := lim c V x _ fun _ => rfl

theorem stable_power (a : On Rᶜ A) (l : M ≤ ball 0) (h : ∀ η > 0, ∀ᶠ i in 𝒰, (x i).Nearly η N A M) :
    (power V c x).Stable 0 N A ((V.isScalingEmbedding₂ one_pos).mod M) := by
  obtain ⟨G, rfl⟩ : ∃ G : E.Sub (Unit ⊕ Unit), (lat G).map .snd = M := by
    obtain ⟨G, eq, -⟩ := ValuedProd.exists_lat_map V fun _ => M
    obtain ⟨i⟩ := nonempty_of_neBot (𝒰 : Filter I)
    exact ⟨G i, by rw [← eq, inf_eq_left.2 l]⟩
  obtain ⟨S, s, sR, sA, sG⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on A).and (eventually_on G)))
  obtain ⟨U, u, room⟩ := exists_room E s
  set M : E.Mod Unit := (lat G).map .snd with hM
  have : Nonempty {C : E.Sub Unit // On U C ∧ On Rᶜ C} := ⟨⟨⊤, Class.top _, Class.top _⟩⟩
  obtain ⟨C, hC⟩ := exists_diagonal_nat (l := (𝒰 : Filter I)) (A := fun _ => {C : E.Sub Unit // On U C ∧ On Rᶜ C})
      (p := fun n i C => rk C.1 ≤ exc N A + 1 / (n + 1) ∧ gens M (M ⊓ sub C.1 ⊔ sub (x i A)) ≤ 1 / (n + 1)) fun n => by
    filter_upwards [h (1 / (n + 1)) (by positivity)] with i ⟨C, o, r, q⟩
    obtain ⟨g, f, p⟩ := room C
    refine ⟨⟨_, p, by simpa only [g.image_compl, Site.image_of_fix fun t m => f t (sR m)] using On.image o g⟩, fun m le => ⟨?_, ?_⟩⟩
    · simp only [Emb.rk_eq]; grw [r, le]
    · rw [← gens_move g] at q
      grw [le]; simpa [-gens_move, M, On.fixed sG f, On.fixed ((x i).on_of_subset s sR a sA) f] using q
  have : HasLim fun i => (C i).1 := .of_on u fun i => (C i).2.1
  have := hasLim c x a
  refine ⟨V.lim fun i => (C i).1, V.on_lim (.of_forall fun i => (C i).2.2),
    ge_of_tendsto' (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (exc N A)) fun n => V.rk_lim_le ((hC n).mono fun _ => And.left), ?_⟩
  have le : (V.isScalingEmbedding₂ one_pos).mod M ≤ ball 0 := by simpa using (V.isScalingEmbedding₂ one_pos).mod_le_iff.2 l
  rw [show (V.isScalingEmbedding₂ one_pos).mod M = (lat (V.lim fun _ => G)).map .snd by simp [M, V.diag_apply]] at le ⊢
  refine (gens_of_le (le_of_forall_le_sup_ball (fun t => ?_) (.of_le le))).le
  obtain ⟨s, p, ts⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop t)).exists
  have cut {K : Lin} [Tensor K] [ValuedField K] (G : K.Sub (Unit ⊕ Unit)) (C : K.Sub Unit) :
      (lat (G ⊓ C.comap .snd)).map .snd = (lat G).map .snd ⊓ sub C := by rw [← lat_inf_sub]; simp [map_inf_comap]
  have lim := ValuedProd.tendsto_len V (.of_forall fun _ => one_pos) (fun _ => G) (fun i => (G ⊓ (C i).1.comap .snd).prod (x i A)) .snd
    ((Mat.snd : Mat (Unit ⊕ Unit) Unit).comp .fst + .snd) p
  simp only [V.lim_prod, lat_prod, map_prod_comp_add, cut, mul_one, div_one] at lim
  have z := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s) fun n =>
    le_of_tendsto lim ((hC n).mono fun i q => (len_le_gens l _ _ p).trans (mul_le_mul_of_nonneg_left q.2 p.le))
  refine (le_of_len (by within) (z.trans (mul_zero s).le)).trans (sup_le_sup (sup_le_sup ?_ inf_le_left) (by gcongr))
  rw [← cut, ← V.lim_comap_snd]; gcongr; exact V.lim_inf_le ..

end SteinbergRankThree.Gauss.MatrixValuedPoint
