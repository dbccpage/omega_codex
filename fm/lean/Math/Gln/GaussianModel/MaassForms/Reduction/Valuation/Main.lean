import Gln.GaussianModel.MaassForms.Reduction.Valuation.Defs
import Gln.GaussianModel.MaassForms.Reduction.Valuation.LangtonLattice
import Gln.GaussianModel.MaassForms.Reduction.Valuation.OrderComparison
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Main

namespace Maass.Reduction
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Reduction.Valuation Remote
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {N : Cover Θ Z}
  {v : L.Place} {𝒰 : Ultrafilter ℕ}

local instance Valuation.neBot_curry : ((𝓝[>] (0 : ℝ)).curry (𝒰 : Filter ℕ)).NeBot :=
  (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial))

namespace Coarse
variable (c : Coarse N v 𝒰)

theorem tendsto_rkAt (f : Mat ι κ) (X : ℕ → N.field.lin.Sub ι) :
    Tendsto (fun p : ℝ × ℕ => rkAt v p.1 f (N.field.incl (X p.2))) ((𝓝[>] 0).curry 𝒰) (𝓝 (rk ((c.ρ (ulim 𝒰 X)).map f))) :=
  tendsto_nhds.2 fun _ o m => eventually_curry_iff.2 <| ((c.tendsto_rk f X).eventually_mem (o.mem_nhds m)).mono fun a m =>
    tendsto_limUnder_rkAt 𝒰 (fun _ => v) (fun _ => a) f _ (o.mem_nhds m)

theorem tendsto_excAt (X Y : ℕ → N.field.lin.Sub ι) : Tendsto (fun p : ℝ × ℕ => excessAtDepth₂ v p.1 (N.field.incl (X p.2)) (N.field.incl (Y p.2)))
    ((𝓝[>] 0).curry 𝒰) (𝓝 (exc (c.ρ (ulim 𝒰 X)) (c.ρ (ulim 𝒰 Y)))) := by
  have : Tendsto (fun p : ℝ × ℕ => rk (Y p.2)) ((𝓝[>] 0).curry 𝒰) _ := (tendsto_rk_ultralimit 𝒰 Y).comp (tendsto_snd.mono_left curry_le_prod)
  simpa [excAt_eq_rkAt, exc, Lin.Sub.sup_eq_map] using (c.tendsto_rkAt (.fst + .snd) fun n => (X n).prod (Y n)).sub this

theorem excess_ultrapowerDiagonal_eq_excAt (X Y : N.field.lin.Sub ι) : exc (c.ρ (udiag 𝒰 _ X)) (c.ρ (udiag 𝒰 _ Y)) = excessAtDepth₂ v 0 (N.field.incl X) (N.field.incl Y) := by
  simpa using tendsto_nhds_unique (c.tendsto_excAt (fun _ => X) fun _ => Y) ((Valuation.tendsto_excAt v _ _).comp (tendsto_fst.mono_left curry_le_prod))

theorem langton {S} (u : ↑𝒰 ≤ (atTop : Filter ℕ)) (h : ∀ (A J : Type) [Fintype A] [Fintype J] (K : A → J → N.field.lin.Sub Unit),
    (∀ i j, K i j ∈ S) → Balanced N.field v fun i j => N.field.incl (K i j)) : Langton c.ρ ((udiag 𝒰 N.field.lin ·) '' S) := by
  intro A J _ _ T K m d η p
  choose B m e using m
  choose Θ mem pk h using fun n : ℕ => h A J B m _ (Nat.one_div_pos_of_nat (n := n)) _ (Nat.one_div_pos_of_nat (n := n))
  refine ⟨ulim 𝒰 fun n => N.field.toLin (Θ n), isPacking_ultralimit fun n => ?_, fun X _ => ?_⟩
  · exact SubField.isPacking_of_emb N.field.incl (by simpa [mem] using pk n)
  obtain ⟨X, rfl⟩ := c.onto X; obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  have r (i : A) : rk (Finset.univ.sup fun j => N.field.incl (B i j)) = rk T := by
    rw [← (d i).1, ← funext (e i), ← Hom.map_finsetSup, ← Hom.map_finsetSup, Emb.rk_eq, Emb.rk_eq]
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left u
  have := le_of_tendsto_of_tendsto (b := (𝓝[>] (0 : ℝ)).curry (𝒰 : Filter ℕ))
    (((((tendsto_rk_ultralimit 𝒰 X).const_sub (rk T)).const_mul (Fintype.card A : ℝ)).sub z).comp (tendsto_snd.mono_left curry_le_prod))
    (tendsto_finsetSum .univ fun i _ => tendsto_finsetSum .univ fun j _ => c.tendsto_excAt (fun n => turn (N.field.toLin (Θ n)) (B i j)) X)
    (eventually_curry_iff.2 <| eventually_mem_nhdsWithin.mono fun a (pa : 0 < a) => (z.eventually_le_const pa).mono fun n l => by
      refine sub_le_iff_le_add.2 (le_trans (by simp [r, mul_sub]) ((h n _ (N.field.incl_mem (X n))).trans ?_))
      simp only [map_turn, N.field.incl_toLin (mem n)]; gcongr; exact monotone_excAt _ _ _ l)
  simp only [ultralimit_turn, ulim_const_eq_ultrapowerDiagonal, e, sub_zero] at this
  exact le_trans (by gcongr 1; simp [p.le]) this

end Coarse

variable [Integers.Large L] (N)

theorem exists_coarse (reg : Motives.RegularPlace v) (𝒰 : Ultrafilter ℕ) : ∃ c : Coarse N v 𝒰, HasConstants c.ρ ((consts N.act.constants_le).upow 𝒰) := by
  obtain ⟨Ω, _, _, red, r, -⟩ := Remote.Reductions.out 𝒰 (fun _ => v) (a := fun _ => 1) (by simp [reg]) (.inl rfl)
  let x := red.comp (N.field.incl.upow 𝒰).toPoint
  have lim {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ℕ → N.field.lin.Sub ι) :
      Tendsto (fun a => limUnder 𝒰 fun n => rkAt v a f (N.field.incl (X n))) (𝓝[>] 0) (𝓝 (rk ((x (ulim 𝒰 X)).map f))) := by
    simpa [x] using r f fun n => N.field.incl (X n)
  have l := N.act.constants_le
  have : HasConstants x ((consts l).upow 𝒰) := by
    refine ⟨(rich_constants₅ l).upow 𝒰, fun X => ?_, ?_⟩
    · exact le_baseConstants_of_swaps ((((rich_constants₅ l).swaps_iff_le_exchangeable (F := ⊤)).2 fun _ _ X _ => exchangeable_consts l X).upow 𝒰) (by simp)
    rintro ι _ _ _ ⟨X, _, a, rfl⟩ ⟨Y, _, b, rfl⟩
    have := lim (.fst + .snd) fun n => (X n).prod (Y n)
    simp only [fun n h => rkAt_neutral v h (.fst + .snd) ((consts_iff l).1 ((consts l).prod (a n) (b n))), ← Hom.map_map, Emb.rk_eq,
      (tendsto_rk_ultralimit 𝒰 fun n => ((X n).prod (Y n)).map (.fst + .snd)).limUnder_eq, tendsto_const_nhds_iff] at this
    simpa [Lin.Sub.sup_eq_map] using this.le
  obtain ⟨k, _, _, _, ρ, j, o, h, e⟩ := this.exists_onto
  exact ⟨{ k, ρ, onto := o, tendsto_rk f X := by simpa only [← e, ← Hom.map_map, Emb.rk_eq] using lim f X }, h⟩

theorem ae_period_le {P : ℝ} (p : 0 < P) : ∀ᵐ v : L.Place, ∀ θ ∈ N.act.periods v, Z.pos θ = P → ∀ z ∈ N.act.periods v, ∀ (c : Coarse N v 𝒰)
    (X Y : (FieldUltrapower 𝒰 N.field.lin).Sub Unit), c.ρ X ≤ c.ρ Y → c.ρ ((aut N z).upow 𝒰 X) ≤ c.ρ ((aut N z).upow 𝒰 Y) := by
  obtain ⟨t, d, pd, bdl, share, small⟩ := exists_scale N.toAbove p
  filter_upwards [small, ae_all_iff.2 fun n => ae_forall_rkAt_zero (t n).f (TopologicalSpace.isSeparable_range (N.act.continuous (t n).mem))]
    with v small zero θ per e z h c X Y l
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
  have lim := c.tendsto_excAt (fun n => aut N z (X n)) fun n => aut N z (Y n)
  rw [SitedFieldEmbedding.uprod_ultralimit, SitedFieldEmbedding.uprod_ultralimit, ← excess_eq_zero₂]
  refine (not_lt.1 fun q => ?_).antisymm (exc_nonneg ..)
  generalize exc (c.ρ (ulim 𝒰 fun n => aut N z (X n))) _ = r at lim q
  have pε : 0 < r * d / 8 := by positivity
  obtain ⟨a, ha, pa⟩ := ((eventually_curry_iff.1 ((c.tendsto_excAt X Y).eventually_lt_const ((excess_eq_zero₂.2 l).trans_lt pε))).and self_mem_nhdsWithin).exists
  obtain ⟨n, hn⟩ := ((small _ (half_pos pa)).eventually_lt_const pε).exists
  have : d / 2 < tail ((Sheaf.sheaf (N.act z (t n).B)).map (t n).f) v 0 := by
    have := zero n _ ⟨z, rfl⟩
    rw [rkAt_eq _ _ _ (bdl n z), h _ _ (t n).mem] at this
    linarith [share n v θ per e, share_map v (t n).f (t n).bdl]
  obtain ⟨b, pb, hb⟩ := exists_lt_tail this
  obtain ⟨b', hb', -, lb⟩ := ((eventually_curry_iff.1 (lim.eventually_const_lt (half_lt_self q))).and (Ioc_mem_nhdsGT (half_pos pb))).exists
  obtain ⟨i, x, y⟩ := (ha.and hb').exists
  have key := excessAtDepth₂_act_le (t n).f N.act h (t n).mem (t n).bdl (bdl n z)
    (fun X x => closure_mono (fun _ m => by exact ⟨m.1, m.2.1, m.2.2 z⟩) (mem_closure_bdl_of_field N x)) pa pb (N.field.incl_mem (X i)) (N.field.incl_mem (Y i))
  have y := y.trans_le (monotone_excAt _ _ _ lb)
  simp only [incl_aut] at x y
  linarith [mul_le_mul y.le hb.le (half_pos pd).le (excAt_nonneg ..)]

instance valuations : Valuations where
  out {L} _ _ _ _ {Θ Z} N {S 𝒰} sep u p := by
    have pos : 0 < Real.log p := Real.log_pos (mod_cast p.2.one_lt)
    have := sep.separableSpace
    have cont : Continuous fun x : S × Z => N.act x.2 (N.field.incl x.1.1) := continuous_prod_of_continuous_lipschitzWith _ 1
      (fun X => N.act.continuous (N.field.incl_mem X.1)) fun z => .of_dist_le_mul fun X Y => by
        simp [(N.act z).dist_eq (N.field.incl_mem X.1) (N.field.incl_mem Y.1), Subtype.dist_eq]
    have zero := ae_forall_rkAt_zero (.fst + .snd) (TopologicalSpace.isSeparable_range (f := fun x : (S × Z) × S × Z =>
      (N.act x.1.2 (N.field.incl x.1.1.1)).prod (N.act x.2.2 (N.field.incl x.2.1.1)))
        (((Lin.Sub.continuous_comap _).comp cont.fst').inf ((Lin.Sub.continuous_comap _).comp cont.snd')))
    filter_upwards [ae_balanced N p pos sep, Motives.ae_liesOver Θ.primes p, (placesOver_ac _ p).ae_le (zero.and (ae_period_le (𝒰 := 𝒰) N pos))]
      with v bal lies ⟨zero, le⟩ z per e
    obtain ⟨c, h⟩ := exists_coarse N lies.regular 𝒰
    have mul {ι : Type} [Finite ι] (u u') (X : N.field.lin.Sub ι) : aut N u' (aut N u X) = aut N (u * u') X :=
      N.field.incl.eq_iff.1 (by simp only [incl_aut, N.act.mul_apply _ _ (N.field.incl_mem X)])
    have inv {ι : Type} [Finite ι] (u) (X : (FieldUltrapower 𝒰 N.field.lin).Sub ι) : (aut N u⁻¹).upow 𝒰 ((aut N u).upow 𝒰 X) = X := by
      obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
      simp only [SitedFieldEmbedding.uprod_ultralimit, mul, mul_inv_cancel]
      exact congrArg _ (funext fun n => N.field.incl.eq_iff.1 (by rw [incl_aut, N.act.one_apply (N.field.incl_mem _)]))
    have same {X Y} (u u') (x : X ∈ S) (y : Y ∈ S) : exc (c.ρ (udiag 𝒰 _ (aut N u X))) (c.ρ (udiag 𝒰 _ (aut N u' Y))) =
        exc (val v (N.act u (N.field.incl X))) (val v (N.act u' (N.field.incl Y))) := by
      rw [c.excess_ultrapowerDiagonal_eq_excAt, excAt_eq_rkAt, excess_val_eq, incl_aut, incl_aut, zero _ ⟨((⟨X, x⟩, u), ⟨Y, y⟩, u'), rfl⟩]
    have per' : z⁻¹ ∈ N.act.periods v := fun ι _ X x => by
      rw [← per _ _ (N.act.mem _ x), ← N.act.mul_apply _ _ x, inv_mul_cancel, N.act.one_apply x]
    refine ⟨c, same, fun {X} u x => eq_of_le_of_rk_le (excess_eq_zero₂.1 ?_) (by simp), fun X Y => (exc_val_le_excessAtDepth v 0 _ _).trans (c.excess_ultrapowerDiagonal_eq_excAt X Y).ge,
      h.exists_induces c.onto (fun _ _ Y => ⟨_, by simpa using inv z⁻¹ Y⟩) ?_ fun X Y => ⟨fun l => ?_, le z per e z per c X Y⟩, c.langton u (bal z per e)⟩
    · rw [mul, same _ _ x x, N.act.mul_apply _ _ (N.field.incl_mem X), per _ _ (N.act.mem _ (N.field.incl_mem X)), excess_self₃]
    · rintro _ _ _ ⟨X, _, x, rfl⟩
      rw [SitedFieldEmbedding.uprod_ultralimit]
      refine SubField.uprod_ultralimit (.of_forall fun n => (consts_iff _).2 ?_)
      have := (consts_iff _).1 (x n); rwa [incl_aut, N.act.const z this]
    · simpa only [inv] using le z per e _ per' c _ _ l

end
end Maass.Reduction
