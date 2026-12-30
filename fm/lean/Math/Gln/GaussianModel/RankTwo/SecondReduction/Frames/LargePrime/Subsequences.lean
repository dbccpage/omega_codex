import Gln.GaussianModel.RankTwo.Points.Grid.Action.IntegralMatrices
import Gln.GaussianModel.RankTwo.Points.Rows.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.PrimePowers
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Representatives
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.ValuedSubfields

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology ValuedField
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (Numbers)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) {ι κ : Type} [Finite ι] [Finite κ] {T : Set Site} {d θ : ℝ}

structure Subseq where
  idx : ℕ → F.I
  tendsto : Tendsto (fun n => (F.p (idx n) : ℕ)) (hyperfilter ℕ) atTop
  limit : ValuedLimit (hyperfilter ℕ) (fun _ => L) fun n => testAt (power W (F.p (idx n)) 1) (F.v (idx n))

def subsequenceFilter : Filter F.Subseq :=
  .ofCountableInter {S | ∃ l : Filter F.I, l.IsCountablyGenerated ∧ ↑F.𝒰 ≤ l ∧ ∀ s : F.Subseq, Tendsto s.idx (hyperfilter ℕ) l → s ∈ S}
    (fun S c h => by
      have := c.to_subtype
      choose l g le m using fun s : S => h s.2
      exact ⟨⨅ s, l s, inferInstance, le_iInf le, fun s t U u => m ⟨U, u⟩ s (tendsto_iInf.1 t _)⟩)
    fun _ _ ⟨l, g, le, m⟩ i => ⟨l, g, le, fun s t => i (m s t)⟩

instance : CountableInterFilter F.subsequenceFilter := countableInter_ofCountableInter ..

instance [HasCopies L] : F.subsequenceFilter.NeBot := forall_mem_nonempty_iff_neBot.1 fun S ⟨l, _, le, m⟩ => by
  have := neBot_of_le (le_inf (le_inf le F.tendsto.le_comap) (le_principal_iff.2 (Grid.Action.ord_pos F)))
  obtain ⟨s, t⟩ := @exists_seq_tendsto _ _ inferInstance this
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  simp only [tendsto_inf, tendsto_comap_iff, tendsto_principal] at t
  obtain ⟨V, -⟩ := ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (fun n => Numbers.power W (F.p (s n)) one_pos) (fun n => F.v (s n))
    (t.2.mono fun _ h => ⟨h, one_pos⟩)
  exact ⟨_, m ⟨s, t.1.2, by simpa using V⟩ t.1.1⟩

variable {F}

@[reducible] def Subseq.far (s : F.Subseq) : Far W := ⟨ℕ, hyperfilter ℕ, fun n => F.p (s.idx n), fun n => F.v (s.idx n), s.tendsto, s.limit⟩

instance [F.Principal] (s : F.Subseq) : s.far.Principal := ⟨fun n => Principal.out (s.idx n)⟩

theorem eventually_tendsto {α : Type*} {u : F.I → α} {l : Filter α} [l.IsCountablyGenerated] (h : Tendsto u F.𝒰 l) :
    ∀ᶠ s in F.subsequenceFilter, Tendsto (fun n => u (s.idx n)) (hyperfilter ℕ) l := ⟨l.comap u, inferInstance, h.le_comap, fun _ => tendsto_comap_iff.1⟩

theorem typical_subsequenceFilter {P : Far W → Prop} (h : ∀ᶠ F in typicalFar W, P F) : ∀ᶠ F in typicalFar W, ∀ᶠ s in F.subsequenceFilter, P s.far := fun ε p =>
  (h ε p).imp fun B h => ⟨h.1, fun F m => (eventually_tendsto (tendsto_principal (s := Bᶜ).2 m)).mono fun s t => h.2 s.far (tendsto_principal.1 t)⟩

theorem eventually_test (X : F.I → L.Sub ι) [HasLim X] (f : Mat ι κ) (p : 0 < θ) :
    ∀ᶠ s in F.subsequenceFilter, test θ f (s.limit.lim fun n => X (s.idx n)) = test θ f (F.limit.lim X) :=
  (eventually_tendsto (F.limit.tendsto_test_lim f X p)).mono fun s t => s.limit.test_lim_eq t

private theorem bdd_test {K : Lin} [Tensor K] [ValuedField K] {P : Type} (p : 0 < θ) (f : Mat ι κ) (X : P → K.Sub ι) : Bdd fun z => test θ f (X z) :=
  .of_mem (a := 0) (b := Nat.card κ) fun _ => ⟨test_nonneg .., (div_le_iff₀' p).2 (len_le_mul_card p.le
    (((twist θ).mono (map_le_ball f (lat_le_ball _))).trans (by simp)))⟩

private theorem map_prod_prod {K : Lin} {μ ν : Type} [Finite μ] [Finite ν] (f : Mat μ ι) (g : Mat ν κ) (X : K.Sub μ) (Y) :
    (X.prod Y).map (f.prod g) = (X.map f).prod (Y.map g) := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := (Equiv.sumArrowEquivProdArrow ι κ _).symm.surjective z
  simp [(Equiv.sumArrowEquivProdArrow μ ν _).symm.surjective.exists, Equiv.sumArrowEquivProdArrow, Sum.elim_eq_iff]
  grind

theorem tendsto_gauss_test (X : ∀ _ : F.I, Lattices.G × Qbar → L.Sub ι) (h : ∀ z : F.Pt, HasLim fun i => X i (z i)) (f : Mat ι κ) (p : 0 < θ) :
    Tendsto (fun i => (pointLaw (F.p i)).prod (slopes (F.p i)) fun a => testAt (power W (F.p i) 1) (F.v i) θ f
      (X i (gaussAt (F.p i) a.1.1 a.2))) F.𝒰
        (𝓝 (F.gauss fun z => test θ f (F.limit.lim fun i => X i (z i)))) :=
  (F.isLimit_w.map₂ (Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i))
    fun i a k => gaussAt (F.p i) a.1 k).tendsto
      (f := fun i z => testAt (power W (F.p i) 1) (F.v i) θ f (X i z)) (fun z => F.limit.tendsto_test_lim f _ p)
      (bdd_test p f _)

def Restricts (M : F.K.Mod ι) (M' : ∀ s : F.Subseq, s.far.K.Mod ι) : Prop := ∃ (μ : Type) (_ : Finite μ) (X : F.I → L.Sub μ) (_ : HasLim X) (f : Mat μ ι),
  (lat (F.limit.lim X)).map f = M ∧ ∀ᶠ s in F.subsequenceFilter, (lat (s.limit.lim fun n => X (s.idx n))).map f = M' s

theorem exists_restricts {M : F.K.Mod ι} (l : M ≤ ball 0) (c : T.Countable) (o : Lies Tᶜ M) : ∃ M', Restricts M M' ∧ ∀ s, Lies Tᶜ (M' s) := by
  obtain ⟨R, e⟩ := ValuedField.exists_image M
  obtain ⟨U, _, u, o⟩ := Lies.exists_countable o
  obtain ⟨g, V, f, -, _, _, off⟩ := exists_perm_fresh u c R
  obtain ⟨X, _, x, k⟩ := F.limit.exists_lim_off c (On.mono off (by sites))
  refine ⟨_, ⟨_, inferInstance, X, ‹_›, .snd, ?_, .of_forall fun _ => rfl⟩, fun s => Class.map _ (lies_lat.2 (s.limit.on_lim (.of_forall fun _ => x _)))⟩
  rw [k, ← move_lat, ← Hom.map_map, IsScalingEmbedding.lat_map_snd, e, inf_of_le_left l, Lies.fixed o f]

namespace Restricts
variable {M N : F.K.Mod ι} {M' N' : ∀ s : F.Subseq, s.far.K.Mod ι}

protected theorem lat (X : F.I → L.Sub ι) [HasLim X] : Restricts (lat (F.limit.lim X)) fun s => lat (s.limit.lim fun n => X (s.idx n)) :=
  ⟨ι, ‹_›, X, ‹_›, 1, by simp⟩

protected theorem ball (p : 0 ≤ d) : Restricts (ball d : F.K.Mod ι) fun _ => ball d := by
  obtain ⟨_, ⟨μ, _, X, _, f, e, -⟩, -⟩ := exists_restricts (F := F) (ι := ι) (ball_le_ball p) Set.countable_empty (lies_ball ..)
  refine ⟨μ, ‹_›, X, ‹_›, f, e, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun θ : ℚ => eventually_imp_distrib_left.2 (eventually_test (θ := θ) X f)] with s h
  have c {K : Lin} [Tensor K] [ValuedField K] (Y : K.Sub μ) : Continuous fun θ => len ((lat Y).map f) (ball θ) :=
    (convexOn_len_ball _ (map_le_ball f (lat_le_ball Y)).within).locallyLipschitz.continuous
  have k := Rat.denseRange_cast.equalizer (c (s.limit.lim fun n => X (s.idx n))) (c (F.limit.lim X)) <| funext fun θ => by
    rcases le_or_gt (θ : ℝ) 0 with l | l
    · simp only [Function.comp, len_of_le (map_le_ball f ((lat_le_ball _).trans (ball_le_ball l)))]
    · exact (div_left_inj' l.ne').1 (h θ l)
  exact ValuedField.map_lat_eq_ball e p fun θ _ => congrArg (· / θ) (congrFun k θ)

protected theorem map (g : Mat ι κ) : Restricts M M' → Restricts (M.map g) fun s => (M' s).map g
  | ⟨μ, _, X, _, f, e, h⟩ => ⟨μ, ‹_›, X, ‹_›, g.comp f, by rw [← e, Lin.Sub.map_map], h.mono fun _ h => by simp only [← h, Lin.Sub.map_map]⟩

protected theorem prod {N : F.K.Mod κ} {N'} : Restricts M M' → Restricts N N' → Restricts (M.prod N) fun s => (M' s).prod (N' s)
  | ⟨_, _, X, _, f, e, h⟩, ⟨_, _, Y, _, g, e', k⟩ => ⟨_, inferInstance, fun i => (X i).prod (Y i), inferInstance, f.prod g, by simp [← e, ← e', map_prod_prod],
    (h.and k).mono fun _ h => by simp [← h.1, ← h.2, map_prod_prod]⟩

protected theorem sup (m : Restricts M M') (n : Restricts N N') : Restricts (M ⊔ N) fun s => M' s ⊔ N' s := by
  simpa only [← Lin.Sub.sup_eq_map] using (m.prod n).map (.fst + .snd)

protected theorem pow {M : F.K.Mod Unit} {M'} : Restricts M M' → Restricts (M.pow κ) fun s => (M' s).pow κ := by
  rintro ⟨μ, _, X, _, f, e, h⟩
  have k {K : Lin} (Y : K.Sub μ) : (Y.right κ).map (.comp (.pull (·, ())) (f.right κ)) = (Y.map f).pow κ := by
    ext y
    refine ⟨?_, fun m => ?_⟩
    · rintro ⟨x, m, rfl⟩; exact Lin.Sub.mem_pow.2 fun k => ⟨_, Lin.Sub.mem_right.1 m k, by simp [funext_iff]⟩
    · choose x m e using Lin.Sub.mem_pow.1 m
      exact ⟨fun p => x p.1 p.2, Lin.Sub.mem_right.2 m, funext fun k => by simpa using congrFun (e k) ()⟩
  exact ⟨_, inferInstance, fun i => (X i).right κ, inferInstance, _, by rw [F.limit.lim_right, lat_right, k, e],
    h.mono fun s h => by rw [s.limit.lim_right, lat_right, k, h]⟩

theorem le_ball : Restricts M M' → M ≤ ball 0 ∧ ∀ᶠ s in F.subsequenceFilter, M' s ≤ ball 0
  | ⟨_, _, _, _, f, e, h⟩ => ⟨e ▸ map_le_ball f (lat_le_ball _), h.mono fun _ e => e ▸ map_le_ball f (lat_le_ball _)⟩

theorem len_sup_ball (p : 0 < d) : Restricts M M' → Restricts N N' → ∀ᶠ s in F.subsequenceFilter, len (M' s) (N' s ⊔ ball d) = len M (N ⊔ ball d) := by
  rintro ⟨_, _, X, _, f, rfl, h⟩ ⟨_, _, Y, _, g, rfl, k⟩
  filter_upwards [h, k, eventually_test Y g p, eventually_test (fun i => (X i).prod (Y i)) (f.comp .fst + g.comp .snd) p] with s h k a b
  rw [← h, ← k, Tests.len_eq _ _ _ _ p, Tests.len_eq _ _ _ _ p, a, ← F.limit.lim_prod, ← b, s.limit.lim_prod]

theorem le (m : Restricts M M') (n : Restricts N N') (l : M ≤ N) : ∀ᶠ s in F.subsequenceFilter, M' s ≤ N' s := by
  filter_upwards [m.le_ball.2, eventually_countable_forall.2 fun j : ℕ => m.len_sup_ball j.cast_add_one_pos n] with s b h
  refine le_of_forall_le_sup_ball (fun t => ?_) b.within
  obtain ⟨j, big⟩ := exists_nat_ge t
  exact ((len_eq_zero (b.trans_within (ball_within_iff.2 ⟨_, le_sup_right⟩))).1 ((h j).trans (len_of_le (le_sup_of_le_left l)))).trans (by gcongr; linarith)

theorem len_eq (m : Restricts M M') (n : Restricts N N') (p : 0 < d) (l : ball d ≤ N) : ∀ᶠ s in F.subsequenceFilter, len (M' s) (N' s) = len M N := by
  filter_upwards [m.len_sup_ball p n, (Restricts.ball p.le).le n l] with s h k
  rwa [sup_of_le_left l, sup_of_le_left k] at h

theorem twist_le (m : Restricts M M') (n : Restricts N N') (p : 0 < θ) (b : ball d ≤ N) (z : 0 ≤ d) (l : twist θ M ≤ N) :
    ∀ᶠ s in F.subsequenceFilter, twist θ (M' s) ≤ N' s := by
  obtain ⟨μ, _, X, _, f, rfl, h⟩ := m
  have key {K : Lin} [Tensor K] [ValuedField K] (X : K.Sub μ) {N : K.Mod ι} (b : ball d ≤ N) :
      twist θ ((lat X).map f) ≤ N ↔ len ((lat X).map (.pair (1 : Mat μ μ) f)) (Lin.Sub.prod (ball θ) N) = len (lat X) (ball θ) := by
    have e : (Lin.Sub.prod (ball θ) N).comap (.pair (1 : Mat μ μ) f) = ball θ ⊓ N.comap f := by ext; simp
    have w : ball d ≤ N.comap f := (ball_le_comap f d).trans (by gcongr)
    rw [len_map _ _ _ ((map_le_ball _ (lat_le_ball X)).trans_within (by rw [← ball_prod]; exact .prod (by within) (by within))), e, len_inf_eq _ _ _, Hom.map_map, Lin.Sub.map_le_iff, ← lat_inf_ball _ p.le, ← len_eq_zero]
    simp
  filter_upwards [h, (Restricts.ball z).le n b, (Restricts.lat X).len_eq (.ball p.le) p le_rfl,
    ((Restricts.lat X).map (.pair (1 : Mat μ μ) f)).len_eq ((Restricts.ball p.le).prod n) (lt_max_of_lt_left (c := d) p)
      (by rw [← ball_prod]; gcongr; exacts [le_max_left .., (ball_le_ball (le_max_right ..)).trans b])] with s h b' u v
  rw [← h, key _ b', u, v, ← key _ b]; exact l

theorem gauss {X : F.I → Lattices.G × Qbar → L.Sub ι} (h : ∀ z : F.Pt, HasLim fun i => X i (z i)) (p : 0 < d) : Restricts M M' → Restricts N N' →
    ∀ᶠ s in F.subsequenceFilter, (s.far.gauss fun z => len (M' s) (N' s ⊔ lat (s.limit.lim fun n => X (s.idx n) (z n)) ⊔ ball d)) =
      F.gauss fun z => len M (N ⊔ lat (F.limit.lim fun i => X i (z i)) ⊔ ball d) := by
  rintro ⟨_, _, Y, _, f, rfl, y⟩ ⟨_, _, Z, _, g, rfl, z⟩
  have k {μ : Type} [Finite μ] (X : F.I → _ → L.Sub μ) (h : ∀ z : F.Pt, HasLim fun i => X i (z i)) (f : Mat μ ι) :=
    (eventually_tendsto (tendsto_gauss_test X h f p)).mono fun s =>
      tendsto_nhds_unique (tendsto_gauss_test (F := s.far) (fun n => X (s.idx n)) (fun _ => inferInstance) f p)
  filter_upwards [y, z, k (fun i z => (Z i).prod (X i z)) (fun _ => inferInstance) (g.comp .fst + Mat.comp 1 .snd),
    k (fun i z => (Y i).prod ((Z i).prod (X i z))) (fun _ => inferInstance) (f.comp .fst + (g.comp .fst + Mat.comp 1 .snd).comp .snd)] with s y z a b
  have e {K : Lin} [Tensor K] [ValuedField K] {P : Type} (w : Weight P) (Y Z) (X : P → K.Sub ι) :
      (w fun z => len ((lat Y).map f) ((lat Z).map g ⊔ lat (X z) ⊔ ball d)) =
        d * ((w fun z => test d (f.comp .fst + (g.comp .fst + Mat.comp 1 .snd).comp .snd) (Y.prod (Z.prod (X z)))) -
          w fun z => test d (g.comp .fst + Mat.comp 1 .snd) (Z.prod (X z))) := by
    rw [← Weight.map_sub _ _ w, ← w.const_mul]
    simp only [← Tests.len_eq _ _ _ _ p, map_lat_prod, Lin.Sub.map_one]
  rw [← y, ← z, e, e]
  simp only [ValuedLimit.lim_prod] at a b
  rw [a, b]

end Restricts
end RankTwoForms.Points.Far
