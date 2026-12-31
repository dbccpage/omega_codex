import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointExistence
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Defs
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.TameJetClass
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.ClassLengths

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology Roofs Algebraicity₂ Jets

variable {K F M : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ}

theorem Jets.seq_bundle (f : K.Hom F) (X) (s : ℕ) : seq f (bundle u (fun _ => X) ^ s) = bundle u (fun _ => (Fun.map f.emb).sysMap X) ^ s :=
  funext fun n => (map_pow ..).trans (congrArg (· ^ s) (map_pow _ X (u n)))

theorem Origin.frequently_map (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (f : K.Hom M) :
    (comap (fun T : MovingFatPoint₂ O B u => T.map f) ((O.map f).lineBundleFatPointFilter B u)).NeBot := comap_neBot fun _ ⟨s, c, l, sub⟩ => by
  have := c.to_subtype
  obtain ⟨T, h⟩ := h.exists_movingFatPoint_map t f (fun j : s => l _ j.2) (fun _ => .one) fun _ => ⟨1, by simp⟩
  exact ⟨T, sub _ fun X m => (h ⟨X, m⟩).1⟩

theorem Origin.tendsto_map {f : K.Hom F} {g : F.Hom M} {h} (e : g.comp f = h) :
    Tendsto (·.map f) (comap (fun T : MovingFatPoint₂ O B u => T.map h) ((O.map h).lineBundleFatPointFilter B u)) ((O.map f).lineBundleFatPointFilter B u) :=
  fun _ ⟨s, c, l, sub⟩ => mem_comap.2 ⟨{T | ∀ X ∈ s, T.Line (seq g X)}, ⟨seq g '' s, c.image _, Set.forall_mem_image.2 fun X m => (l X m).map (changes g u),
    fun _ h X m => h _ ⟨X, m, rfl⟩⟩, fun T h => sub _ fun X m => (T.line_comp e (l X m)).1 (h X m)⟩

theorem Surf.length_cls_sub_le (X Y) : ‖K.S.V.family.cls (fun _ => X) - K.S.V.family.cls fun _ => Y‖ ≤ 2 * ‖K.S.cls X - K.S.cls Y‖ := by
  have e : ‖K.S.V.family.cls (fun _ => X) - K.S.V.family.cls fun _ => Y‖ ^ 2 = letI α := K.S.cls X - K.S.cls Y; (α.1 0 + α.1 1) ^ 2 - Surf.dot α α := by
    rw [length_sq, dot_rulings]
    simp only [map_sub, LinearMap.sub_apply, dot_sub_left, dot_sub_right, dot_cls, dot_apply]; rfl
  generalize K.S.cls X - K.S.cls Y = α at e
  have (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm α.1 i).trans (norm_fst_le α)) 2
  simp only [Real.norm_eq_abs, sq_abs] at this
  exact le_of_sq_le_sq (by linear_combination e - dot_self α + this 0 + this 1 + 2 * pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le α) 2) (by positivity)

theorem exists_near_terms {e : K.Hom F} (Q : Residue e) {A k : ℕ} {η θ c : ℝ} {X X'} (small : O.Small B) (stage : ∀ {L} (f : K.Hom L), (O.map f).Stage B A η k θ)
    (x : F.S.Fixed X) (x' : Q.N.S.Fixed X') (d : ∀ i, F.S.V.family.deg (fun _ => X) i + 3 * η ≤ A) (d' : ∀ i, Q.N.S.V.family.deg (fun _ => X') i + 3 * η ≤ A)
    (near : k ^ 22 * ‖Q.near.cl (Q.N.S.cls X') - Q.far.cl (F.S.cls X)‖ ≤ θ / 16)
    (far : ∃ᶠ u in often (hyperfilter ℕ : Filter ℕ), ∀ᶠ T in (O.map e).lineBundleFatPointFilter B u,
      letI L := bundle u (fun _ => X) ^ k ^ 22; ‖(F.scaled u).cls (T.jets L) - (F.scaled u).cls L‖ ≤ c) :
    ∃ (u : ℕ → ℕ) (G : _), (∀ n, 0 < u n) ∧ Tendsto u (hyperfilter ℕ) atTop ∧ (Q.N.scaled u).Converges G ∧ (Q.N.scaled u).NormLe G (trimConst * (A * k ^ 22)) ∧
      (∃ r, ∀ᶠ n in hyperfilter ℕ, (G n).size ≤ r * (G n).rank) ∧
      (∀ B', B ≤ B' → B'.radius < B.radius → letI V := K.S.cls (O.prod B.members)
        (O.map Q.base).variation B' u G ≤ Surf.dot V V / (B.radius * O.weight B) * B'.radius + 2 * (1 / k ^ 2)) ∧
      letI r : ℝ := 1 / k ^ 2 * (A * k ^ 22)
      ∀ᶠ n in hyperfilter ℕ, ∃ Y, ‖F.S.cls Y - (k ^ 22 * u n : ℝ) • F.S.cls X‖ ≤ (c + 2 * r) * u n ∧ ‖Q.near.cl (Q.N.S.cls (G n)) - Q.far.cl (F.S.cls Y)‖ ≤ 7 * r * u n := by
  have h := stage (Q.far.comp e)
  have r0 : (0 : ℝ) < 1 / k ^ 2 * (A * k ^ 22) := by have := h.le; have := h.large.1; positivity
  have y : Q.Ω.S.V.family.Rational fun _ => (Fun.map Q.far.emb).sysMap X := (change Q.far).family.rational x
  have y' : Q.Ω.S.V.family.Rational fun _ => (Fun.map Q.near.emb).sysMap X' := (change Q.near).family.rational x'
  have roof := often_tight (y'.pow (k ^ 22)) (y.pow (k ^ 22)) h.pos <| by
    rw [cls_pow y, cls_pow y', ← smul_sub, norm_smul, Real.norm_natCast, Nat.cast_pow]
    rw [Q.near.change.cl_cls x', Q.far.change.cl_cls x, ← Balls.sysMap_eq, ← Balls.sysMap_eq] at near
    grw [Surf.length_cls_sub_le]; linarith
  obtain ⟨u, far, ⟨pos, top⟩, ⟨R, t', t⟩, m, m', w, w'⟩ := (far.and_eventually ((often_of_slow (slow_pos.and slow_tendsto)).and (roof.and
    (((stage e).mild x d fun _ => le_rfl).and (((stage Q.base).mild x' d' fun _ => le_rfl).and
      ((h.mild y (fun i => le_of_eq_of_le (congrArg (· i + _) ((change Q.far).family.deg x.over)) (d i)) fun _ => le_rfl).and
        (h.mild y' (fun i => le_of_eq_of_le (congrArg (· i + _) ((change Q.near).family.deg x'.over)) (d' i)) fun _ => le_rfl))))))).exists
  rw [map_pow] at t t'
  have l := (Rational.line_bundle x pos top).pow (k ^ 22)
  have l' := (Rational.line_bundle x' pos top).pow (k ^ 22)
  have := Origin.frequently_map small top (Q.far.comp e)
  obtain ⟨T, ⟨far, ⟨H, trim, mild⟩, j, -⟩, ⟨line, ⟨H', trim', mild'⟩, j', -⟩, ⟨-, -, -, w⟩, -, -, -, w'⟩ :=
    (((Origin.tendsto_map (g := Q.far) rfl).eventually (far.and (m (l.tight.mono h.pos.le)))).and (((Origin.tendsto_map Q.comm).eventually
      ((Origin.eventually_line l').and (m' (l'.tight.mono h.pos.le)))).and (tendsto_comap.eventually ((w t).and (w' t'))))).exists
  obtain ⟨G, g, a, -⟩ := trim.exists_tame j mild
  obtain ⟨G', g', a', norm, size, var⟩ := trim'.exists_tame j' mild'
  refine ⟨u, G', pos, top, g', norm, size, fun B' le lt => (var B').trans (add_le_add ((line.variation_jets le lt).trans_eq ?_) le_rfl), ?_⟩
  · rw [small.proper.weight_map, ← Q.base.change.dot_cl, Q.base.change.cl_cls (O.fixed_prod _), O.prod_map, Balls.sysMap_eq]
  rw [← seq_bundle, cls_congr (𝓕 := Q.Ω.scaled u) (T.jets_comp (f := e) (g := Q.far) rfl l.over)] at w
  rw [← seq_bundle, cls_congr (𝓕 := Q.Ω.scaled u) (T.jets_comp Q.comm l'.over)] at w'
  have b := ((changes Q.far u).length_cls_sub j g.rational).trans_le a
  have b' := ((changes Q.near u).length_cls_sub j' g'.rational).trans_le a'
  have conv : (F.scaled u).Converges (bundle u (fun _ => X) ^ k ^ 22) := by
    convert (Rational.converges_pow (k := fun n => u n * k ^ 22) (t := k ^ 22) x top (by simp [(pos _).ne'])).2 using 2
    exact (pow_mul ..).symm
  filter_upwards [g.term, g'.term, Surf.eventually_norm_cls_sub (c := c + 2 * (1 / k ^ 2 * (A * k ^ 22))) pos g conv
    ((le_of_eq_of_le (by rw [sub_sub_sub_cancel_left]) (norm_sub_le_of_le far a)).trans_lt (by linarith)),
    Surf.eventually_norm_cls_sub (c := 7 * (1 / k ^ 2 * (A * k ^ 22))) pos ((changes Q.near u).converges_sys g') ((changes Q.far u).converges_sys g)
      ((le_of_eq_of_le (congrArg _ (by simp only [changes_sys]; abel)) (norm_sub_le_of_le (norm_add_le_of_le w b) (norm_add_le_of_le w' b'))).trans_lt (by linarith))]
    with n g g' p q
  refine ⟨G n, ?_, by rwa [Q.near.change.cl_cls g', Q.far.change.cl_cls g, ← Balls.sysMap_eq, ← Balls.sysMap_eq]⟩
  rwa [mul_smul, ← Surf.cls_pow x, ← Nat.cast_pow, ← Surf.cls_pow (x.pow _), Nat.cast_pow]

end RankTwoForms
