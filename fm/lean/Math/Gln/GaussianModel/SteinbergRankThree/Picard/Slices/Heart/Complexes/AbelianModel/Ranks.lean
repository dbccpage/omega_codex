import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel.Subquotients
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.Basic

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Subquot
open GaussianFoundations CategoryTheory Limits Cubes

variable {L : Lin} {E F G H : Obj L}

theorem ker_le_of {f : E ⟶ F} {X} (h : ∀ {K} (k : K ⟶ E), k ≫ f = 0 → range k ≤ X) : ker f ≤ X :=
  let ⟨_, k, _, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); e ▸ h k (comp_eq_zero.2 e.le)

theorem le_range_of {f : E ⟶ F} {X} (h : ∀ {Q} (q : F ⟶ Q), f ≫ q = 0 → X ≤ ker q) : X ≤ range f :=
  let ⟨_, q, _, e⟩ := exists_quot_of_le (le_range f) (range_le f); e ▸ h q (comp_eq_zero.2 e.ge)

theorem le_ker_comp (f : E ⟶ F) (g : F ⟶ G) : ker f ≤ ker (f ≫ g) := ker_le_of fun _ h => comp_eq_zero.1 (by simp [reassoc_of% h])

theorem range_comp_le (f : E ⟶ F) (g : F ⟶ G) : range (f ≫ g) ≤ range g := le_range_of fun _ h => comp_eq_zero.1 (by simp [h])

@[simp] theorem ker_neg (f : E ⟶ F) : ker (-f) = ker f := le_antisymm (by simpa using le_ker_comp (-f) (-𝟙 _)) (by simpa using le_ker_comp f (-𝟙 _))

@[simp] theorem range_neg (f : E ⟶ F) : range (-f) = range f :=
  le_antisymm (by simpa using range_comp_le (-𝟙 _) f) (by simpa using range_comp_le (-𝟙 _) (-f))

@[simp] theorem ker_lift (f : E ⟶ F) (g : E ⟶ G) : ker (biprod.lift f g) = ker f ⊓ ker g := by
  obtain ⟨K, k, -, e⟩ := exists_sub_of_le (le_inf (le_ker f) (le_ker g)) (inf_le_of_left_le (ker_le f))
  refine (le_inf (by simpa using le_ker_comp (biprod.lift f g) biprod.fst) (by simpa using le_ker_comp (biprod.lift f g) biprod.snd)).antisymm ?_
  rw [← e, ← comp_eq_zero]
  ext <;> simp [comp_eq_zero.2 (e.trans_le inf_le_left), comp_eq_zero.2 (e.trans_le inf_le_right)]

@[simp] theorem range_desc (f : E ⟶ G) (g : F ⟶ G) : range (biprod.desc f g) = range f ⊔ range g := by
  obtain ⟨Q, q, -, e⟩ := exists_quot_of_le (le_sup_of_le_left (le_range f)) (sup_le (range_le f) (range_le g))
  refine le_antisymm ?_ (sup_le (by simpa using range_comp_le biprod.inl (biprod.desc f g)) (by simpa using range_comp_le biprod.inr (biprod.desc f g)))
  rw [← e, ← comp_eq_zero]
  ext <;> simp [comp_eq_zero.2 (le_sup_left.trans e.ge), comp_eq_zero.2 (le_sup_right.trans e.ge)]

theorem shortExact_iff {S : ShortComplex (Obj L)} : S.ShortExact ↔ ker S.f = S.X₁.bot ∧ range S.f = ker S.g ∧ range S.g = S.X₃.top := by
  refine ⟨fun h => ⟨(mono_iff.1 h.mono_f).antisymm (le_ker _), ?_, (range_le _).antisymm (epi_iff.1 h.epi_g)⟩, fun ⟨a, b, c⟩ => ?_⟩
  · have := h.mono_f
    exact (comp_eq_zero.1 S.zero).antisymm (ker_le_of fun k z => (h.exact.lift' k z).elim fun _ e => e ▸ range_comp_le ..)
  · have := mono_iff.2 a.le
    exact .mk' (S.exact_of_f_is_kernel (isKernel b)) this (epi_iff.2 c.ge)

variable [GaussianFoundations.Ranked L]

theorem rk_range (f : E ⟶ F) : rk (range f) - rk F.bot = rk E.top - rk (ker f) := by
  have a : f.graph.map .fst = E.top := SetLike.ext fun _ => Lin.Sub.mem_map_fst.trans ⟨fun ⟨_, h⟩ => (f.mem h).1, f.total⟩
  have b : f.graph.comap .inr = F.bot := SetLike.ext fun _ => by rw [← Lin.Sub.relImage_bot]; simpa using f.null (zero_mem _)
  rw [← a, ← b, ker, range, Lin.Sub.relPreimage_bot]
  linarith [rk_map_fst_add f.graph, rk_map_snd_add f.graph]

instance : Cubes.Ranked (Obj L) where
  rank E := rk E.top - rk E.bot
  nonneg E := sub_nonneg.2 (rk_mono E.le)
  add {S} h := by
    obtain ⟨a, b, c⟩ := shortExact_iff.1 h
    linarith [a ▸ b ▸ rk_range S.f, c ▸ rk_range S.g]

theorem rank_eq (E : Obj L) : rank E = rk E.top - rk E.bot := rfl

theorem ran_eq_ker (f : E ⟶ F) : ran f = rk E.top - rk (ker f) := by
  have e : ker (factorThruImage f) = ker f := le_antisymm (by simpa using le_ker_comp (factorThruImage f) (image.ι f))
    (ker_le_of fun _ h => comp_eq_zero.1 (comp_factorThruImage_eq_zero h))
  rw [← e, ← rk_range, (range_le (factorThruImage f)).antisymm (epi_iff.1 inferInstance)]; rfl

theorem ran_eq_range (f : E ⟶ F) : ran f = rk (range f) - rk F.bot := by rw [ran_eq_ker, rk_range]

theorem shortExact_of_le (S : ShortComplex (Obj L)) (h : rank S.X₁ + rank S.X₂ + rank S.X₃ ≤ 2 * ran S.f + 2 * ran S.g) : S.ShortExact := by
  have l := comp_eq_zero.1 S.zero
  have eq {s : Shape} {X Y : L.Sub s.I} (l : X ≤ Y) (h : rk Y ≤ rk X) : X = Y := l.eq_of_not_lt fun l => (rk_strictMono l).not_ge h
  simp only [rank_eq] at h
  refine shortExact_iff.2 ⟨(eq (le_ker _) ?_).symm, eq l ?_, eq (range_le _) ?_⟩ <;>
    linarith [ran_eq_ker S.f, ran_eq_ker S.g, rk_range S.f, rk_range S.g, rk_mono l, rk_mono (le_ker S.f), rk_mono (range_le S.g)]

theorem bicartesian_of_le {f f' : E ⟶ F} {g g' : F ⟶ G} (w : CommSq f f' g g')
    (h : rank E + 2 * rank F + rank G ≤ 2 * ran (biprod.lift f f') + 2 * ran (biprod.desc g (-g'))) : BicartesianSq f f' g g' := by
  rw [two_mul, ← Maass.Varieties.Printed.Divisors.Hall.rank_biprod] at h
  refine .of_isPullback_isPushout (.of_isLimit' w (w.isLimitEquivIsLimitKernelFork.symm (shortExact_of_le w.shortComplex' h).fIsKernel))
    (.of_isColimit' w (w.isColimitEquivIsColimitCokernelCofork.symm (shortExact_of_le w.shortComplex (h.trans_eq ?_)).gIsCokernel))
  change _ = 2 * ran (biprod.lift f (-f')) + 2 * ran (biprod.desc g g')
  simp [ran_eq_ker (biprod.lift _ _), ran_eq_range (biprod.desc _ _)]

end SteinbergRankThree.Picard.Slices.Subquot
