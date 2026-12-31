import Gln.GaussianModel.SteinbergForms.Sheets.Tightness.Limit
import Gln.GaussianModel.SteinbergForms.Sheets.Tightness.Lines
import Gln.GaussianModel.SteinbergForms.Sheets.Tightness.Places
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.FarType
import Gln.GaussianModel.SteinbergForms.Sheets.Valuations.RankPreservation
import Gln.GaussianModel.SteinbergForms.Legs.Germs

noncomputable section

namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree Lines Tight

section
variable [SteinbergRankThree.Datum] {L K : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z} {σ : Scale} [Tensor K]
  [ValuedField K] [AdicField σ K] {𝒦 𝒥 : Ultrafilter ℕ} {e : Maass.PPoint N.field K} {φ : Z} (s : Sheet N e φ 𝒦) {ι : Type} [Finite ι]

variable (Z) in
def shrink (j : ℕ) : Z := Z.real (-(j * Real.log ℓ))

def Sheet.IsTight (𝒥 : Ultrafilter ℕ) : Prop := ∀ ⦃P : Power K 𝒦⦄ (F : Fibre P) ⦃Z' : GaussianFoundations.Flow⦄ ⦃M : GaussianFoundations.Integers.Cover Θ Z'⦄ ⦃Ω : Lin⦄ [Tensor Ω] [ValuedField Ω]
  ⦃i : SitedFieldEmbedding P.V.K Ω⦄ (l : SteinbergForms.Legs M Ω), IsScalingEmbedding i 1 → (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Θ.field X → l.fst X = i (P.diag (e X)) ∧ l.snd X = i (s.leg F X)) →
    ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (X), ∀ ε > 0, ∃ C > 0, ∀ᶠ j in 𝒥,
      rk (Lin.Sub.map f X) ≤ test (C * (ℓ : ℝ)⁻¹ ^ j) f (l.emb ((legs M).act (shrink Z' j, shrink Z' j) X)) + ε

namespace Tight

omit [SteinbergRankThree.Datum] in
theorem map_of_sameType {E Ω : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω] (y : Galois.Point E Ω) {k : SubField E} {j : PartialFieldEmb k Ω} {G : Type} {A : G → E.Sub Unit}
    (h : SameType j A (y <| A ·)) (c : ∀ {ι : Type} [Finite ι] {X : E.Sub ι}, k X → y X = j X) {κ : Type} [Finite κ] (f : GaussianFoundations.Mat ι κ) {X} (m : k.adjoin A X) :
    rk (X.map f) ≤ rk ((y X).map f) := by
  have r {ι : Type} [Finite ι] {X : E.Sub ι} (m : k.adjoin A X) : rk (h.extend X) = rk (y X) := by rw [h.extend.rk_eq m, y.rk_eq]
  let C : SubField E :=
    { toClass := (k.adjoin A).sep (fun X => y X = h.extend X) (by simp)
        (fun X Y a b p q => eq_of_le_of_rk_le (by rw [h.extend.map_inf a b, ← p, ← q]; exact le_inf (y.mono inf_le_left) (y.mono inf_le_right)) (r (Class.inf _ a b)).le)
        (fun f X a p => (eq_of_le_of_rk_le (by rw [h.extend.map_map f a, ← p]; exact y.map_le ..) (r (Class.map _ a)).ge).symm)
        fun f X a p => eq_of_le_of_rk_le (by rw [h.extend.map_comap f a, ← p]; exact y.comap_le ..) (r (Class.comap _ a)).le
      closed ι _ := ((k.adjoin A).closed ι).isClosed_eq y.toSpec.continuous.continuousOn
        (continuousOn_iff_continuous_domRestrict.2 (h.extend.continuous (·.2) continuous_subtype_val))
      perm_mem g X m := ⟨SubField.perm_mem _ g m.1, (y.map_perm g X).trans ((congrArg (perm g ·) m.2).trans (h.extend.map_perm g m.1).symm)⟩ }
  have : y X = h.extend X := ((SubField.adjoin_le (F := C)).2 ⟨fun _ _ _ m => ⟨SubField.adjoin_const m, (c m).trans (h.extend_const m).symm⟩,
    fun g => ⟨k.adjoin_self A g, (h.extend_gen g).symm⟩⟩ m).2
  rw [this, ← h.extend.map_map f m, h.extend.rk_eq (Class.map _ m)]

omit [SteinbergRankThree.Datum] in
theorem map_of_graphs {Ω : Lin} [Tensor Ω] [Complete Ω] (y : Galois.Point (LegField N) Ω) {G : Type} {A : G → L.Sub Unit} (gen : (constants L).adjoin A = Θ.field)
    (first : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, Θ.field X → Θ.field Y → exc X Y ≤ exc (y ((legs N).fst X)) (y ((legs N).fst Y))) {z : ℕ → Z}
    (far : Tendsto z atTop (remote Z)) (h : ∀ (r) (p : Fin r → _) (g : Fin r → G) (Y n), Θ.field Y →
      exc (N.act (z n) (.pi fun a => perm (p a) (A (g a)))) Y ≤ exc (y ((legs N).snd (.pi fun a => perm (p a) (A (g a))))) (y ((legs N).fst Y)))
    {κ : Type} [Finite κ] (f : GaussianFoundations.Mat ι κ) (X) : rk ((y X).map f) = rk (X.map f) := by
  let k := ((legs N).fst.restrict N.le).range
  have mem (g) : Θ.field (A g) := gen.le (SubField.adjoin_self _ A g)
  have le : ((legs N).snd.restrict N.le).range ≤ k.adjoin ((legs N).snd <| A ·) := (PartialFieldEmb.range_le _).2 fun _ _ _ m =>
    ((SubField.adjoin_le (F := into (legs N).snd (k.adjoin ((legs N).snd <| A ·)))).2 ⟨fun _ _ X n => 
      ⟨N.act.constants_le n, SubField.adjoin_const ⟨X, Θ.constants_le n, ((legs N).snd_neutral n).symm⟩⟩,
      fun g => ⟨N.le (mem g), k.adjoin_self ((legs N).snd <| A ·) g⟩⟩ (gen.ge m)).2
  have r := GaussianFoundations.Integers.rich Θ.constants_le
  have rich : (k.adjoin ((legs N).snd <| A ·)).Rich := (r.range _).hasPackingsAndSwaps_of_le_of_le (k.le_adjoin _)
    (le_top.trans ((legs_field N).ge.trans ((legs N).field_le_of_neutral fun _ _ X n => ⟨X, Θ.constants_le n, rfl⟩)))
  let j := (y.toPPoint k).toPartialFieldEmb <| by
    rintro ι _ _ _ ⟨X, a, rfl⟩ ⟨Y, b, rfl⟩
    simpa [exc, y.rk_eq] using ((legs N).fst.exc_apply_apply (N.le a) (N.le b)).trans_le (first a b)
  refine Eigen.point_map (((N.galExt.isGaloisExt.map (legs N).fst).enlarge (r.range _) (k.le_adjoin _)).sup rich
    ((N.galExt.isGaloisExt.map (legs N).snd).enlarge (r.range _) le)) rich (y.toPPoint _) (fun _ _ _ _ f _ => map_of_sameType y (j := j) (.of_pi ?_) (fun _ => rfl) f) f
    (((legs_field N).ge.trans (sup_le_sup le_sup_right le_sup_right) : (⊤ : SubField _) ≤ _ ⊔ _ ⊔ (_ ⊔ _)) trivial)
  rintro r p g _ ⟨Y, b, rfl⟩
  have m (a) := N.le (Θ.field.perm_mem (p a) (mem (g a)))
  have a := Class.pi _ m
  have e : (.pi fun a => perm (p a) ((legs N).snd (A (g a)))) = (legs N).snd (.pi fun a => perm (p a) (A (g a))) := by
    simp only [(legs N).snd.map_pi m, (legs N).snd.map_perm _ (N.le (mem _))]
  simp only [← y.map_perm, ← Lax.map_pi, e]
  replace h := (h r p g Y · b)
  generalize (Lin.Sub.pi fun a => perm (p a) (A (g a))) = X at *
  refine le_antisymm ?_ ((y.rk_eq _).ge.trans (rk_mono (le_inf (y.mono inf_le_left) (y.mono inf_le_right))))
  refine (ge_of_tendsto' (((legs N).tendsto (N.le b) a).comp far) fun n => ?_).trans_eq (congrArg rk (inf_comm ..))
  have := h n
  rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, y.rk_eq, (legs N).snd.rk_eq a, (N.act _).rk_eq a, sub_le_sub_iff_left, inf_comm _ Y] at this

variable {s}

theorem leg_eq (h : s.FromLines) {X : L.Sub Unit} (m : Θ.field X) (r : Realisable fun j => e (N.act (φ ^ j) X)) {P : Power K 𝒦} (F : Fibre P) :
    s.leg F X = generic F fun j => e (N.act (φ ^ j) X) := by
  obtain ⟨⟨f, eq⟩, G, A, gen, h⟩ := h
  have mem (g) : Θ.field (A g) := gen.le (SubField.adjoin_self _ A g)
  let u (j : ℕ) := (f.comp (N.act (φ ^ j)) fun _ _ _ => N.act.mem _).restrict N.le
  have same {X : L.Sub Unit} (m : Θ.field X) : (u · X) = fun j => e (N.act (φ ^ j) X) := funext fun _ => eq _ _ (N.act.mem _ (N.le m))
  obtain ⟨x, c, a, -⟩ := exists_leg (k := constants L) (A := fun g : Option G => g.elim X A)
    ((SubField.adjoin_le.2 ⟨Θ.constants_le, Option.forall.2 ⟨m, mem⟩⟩).antisymm (gen.ge.trans (SubField.adjoin_comp_le (A := fun g : Option G => g.elim X A) some))) u
    (fun j _ _ _ n => by simp [u, N.act.const _ n]) (Option.forall.2 ⟨(congrArg Realisable (same m)).mpr r, fun g => (congrArg Realisable (same (mem g))).mpr (h g).1⟩) F
  refine (PartialFieldEmb.ext_adjoin ((s.leg F).restrict (gen.le.trans N.le)) (x.restrict gen.le) (fun C n => ?_) (fun g => ?_) (gen.ge m)).trans
    ((a none).trans (congrArg (generic F) (same m)))
  · simp [c n, u, N.act.const _ n, eq _ _ (N.act.constants_le n), Zeros.leg_neutral s F n]
  · exact ((h g).2 _ F).trans ((a (some g)).trans (congrArg (generic F) (same (mem g)))).symm

theorem le_excess_lim_shrink {f : PartialFieldEmb N.field K} (dil : ScalesOrdersByNorm N f φ) (pos : Z.pos φ = Real.log ℓ) {P : Power K 𝒦} (W : ValuedProd 𝒥 (fun _ => P.V.K) ((ℓ : ℝ)⁻¹ ^ ·))
    {X Y : L.Sub ι} (a : Θ.field X) (b : Θ.field Y) :
    exc X Y ≤ exc (W.lim fun j => P.diag (f (N.act (shrink Z j) X))) (W.lim fun j => P.diag (f (N.act (shrink Z j) Y))) := by
  rw [← f.exc_apply_apply (N.le a) (N.le b)]
  refine le_of_tendsto (tendsto_excMod_atTop _ _) ((eventually_gt_atTop 0).mono fun θ p =>
    (ge_of_tendsto' (W.tendsto_excMod_lim (.of_forall scale_pos) _ _ p) fun j => ?_).trans (reducedExcess_le_excess _ _ p))
  have e : Z.pos (shrink Z j) = Z.pos (φ ^ (-j : ℤ)) := by simp [shrink, pos]
  rw [(P.V.isScalingEmbedding₂ one_pos).excMod_eq _ _ (mul_pos p (scale_pos j)), N.apply_eq N.toAbove e a, N.apply_eq N.toAbove e b, ← (dil.zpow (-j)).excMod_eq (N.le a) (N.le b) p]
  simp [Flow.exp, pos, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (one_pos.trans Bop.one_lt)]

theorem le_excess_lim_shrink_pi_perm {f : PartialFieldEmb N.field K} {P : Power K 𝒦} {F : Fibre P} {x : PartialFieldEmb N.field P.V.K} (W : ValuedProd 𝒥 _ _) {r n} {A : Fin r → L.Sub Unit}
    (m : ∀ a, N.field (A a)) (p : Fin r → Equiv.Perm Site)
    (h : ∀ a, ∀ ε > 0, Joins F W n ε (W.lim fun j => P.diag (f (N.act (φ ^ n) (N.act (shrink Z j) (A a))))) (W.lim fun j => x (N.act (shrink Z j) (A a)))) (Y : ℕ → _) :
    exc (W.lim fun j => P.diag (f (N.act (shrink Z j) (N.act (φ ^ n) (.pi fun a => perm (p a) (A a)))))) (W.lim fun j => P.diag (Y j)) ≤
      exc (W.lim fun j => x (N.act (shrink Z j) (.pi fun a => perm (p a) (A a)))) (W.lim fun j => P.diag (Y j)) := by
  have key (y : PartialFieldEmb N.field P.V.K) (z : ℕ → Z) :
      (W.lim fun j => y (N.act (z j) (.pi fun a => perm (p a) (A a)))) = .pi fun a => perm (p a) (W.lim fun j => y (N.act (z j) (A a))) := by
    let u := (W.point.toPPoint ⊤).comp (PartialFieldEmb.ulim 𝒥 fun j => y.comp (N.act (z j)) fun _ _ _ => N.act.mem _).toPPoint fun _ _ _ _ => trivial
    exact (u.map_pi fun a => N.field.perm_mem _ (m a)).trans (congrArg _ (funext fun a => u.map_perm _ (m a)))
  have := excess_pi_le_of_joins (fun a ε q => (h a ε q).copy (p a)) Y
  have first := key (P.diag.compPartialFieldEmb f) (shrink Z · * φ ^ n)
  simp only [SitedFieldEmbedding.compPartialFieldEmb_apply] at first
  simp only [N.act.apply_apply _ _ (m _), ← first, ← key] at this
  simpa only [N.act.apply_apply _ _ (Class.pi _ fun a => N.field.perm_mem (p a) (m a)), shrink, (Z.real_comm _ (φ ^ n) : _ = _)] using this

theorem isTight_of_joins {f : PartialFieldEmb N.field K} (eq : f.toPPoint = e) (dil : ScalesOrdersByNorm N f φ) (pos : Z.pos φ = Real.log ℓ) (free : (𝒥 : Filter ℕ) ≤ atTop) {G : Type}
    {A : G → L.Sub Unit} (gen : (constants L).adjoin A = Θ.field) (h : ∀ (P : Power K 𝒦) (F : Fibre P) (W : ValuedProd 𝒥 _ _) (g n), ∀ ε > 0,
      Joins F W n ε (W.lim fun j => P.diag (e (N.act (φ ^ n) (N.act (shrink Z j) (A g))))) (W.lim fun j => s.leg F (N.act (shrink Z j) (A g)))) : s.IsTight 𝒥 := by
  intro P F Z' M Ω _ _ i l sc ext ι κ _ _ m X ε p
  subst eq
  have : Unbounded (𝒥 : Filter ℕ) := .of_le_atTop free
  obtain ⟨V, -⟩ := exists_valuedProd 𝒥 (fun _ => Ω) (.of_forall scale_pos)
  obtain ⟨W, -⟩ := exists_valuedProd 𝒥 (fun _ => P.V.K) (.of_forall scale_pos)
  obtain ⟨y, ey⟩ : ∃ y : Galois.Point (LegField M) V.K, ∀ {ι : Type} [Finite ι] (X : (LegField M).Sub ι),
      y X = V.lim fun j => l.emb ((legs M).act (shrink Z' j, shrink Z' j) X) :=
    ⟨V.point.comp (SitedFieldEmbedding.ulim 𝒥 fun j => l.emb.comp (((legs M).act (shrink Z' j, shrink Z' j)).after (.id _) (by simp))).toPoint, fun _ => rfl⟩
  have flow {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) (j) : M.act (shrink Z' j) X = N.act (shrink Z j) X := M.apply_eq N.toAbove (by simp [shrink]) m
  have one {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) : y ((legs M).fst X) = V.lim fun j => i (P.diag (f (N.act (shrink Z j) X))) := by
    simp only [ey, (legs M).act_fst _ (M.le m), flow m, l.emb_fst (M.le (N.apply_mem _ m)), (ext (N.apply_mem _ m)).1, PartialFieldEmb.toPPoint_apply]
  have two {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) : y ((legs M).snd X) = V.lim fun j => i (s.leg F (N.act (shrink Z j) X)) := by
    simp only [ey, (legs M).act_snd _ (M.le m), flow m, l.emb_snd (M.le (N.apply_mem _ m)), (ext (N.apply_mem _ m)).2]
  have same {ι : Type} [Finite ι] (X Y : ℕ → P.V.K.Sub ι) : exc (V.lim (i <| X ·)) (V.lim (i <| Y ·)) = exc (W.lim X) (W.lim Y) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_excMod_atTop (V.lim (i <| X ·)) _) (tendsto_excMod_atTop (W.lim X) _) ((eventually_gt_atTop 0).mono fun θ p =>
      tendsto_nhds_unique ((V.tendsto_excMod_lim (.of_forall scale_pos) (i <| X ·) (i <| Y ·) p).congr fun j => by
        rw [sc.excMod_eq _ _ (mul_pos p (scale_pos j)), mul_one]) (W.tendsto_excMod_lim (.of_forall scale_pos) X Y p))
  have := map_of_graphs y gen (fun ι _ X Y a b => by rw [one a, one b, same]; exact le_excess_lim_shrink dil pos W a b)
    ((tendsto_real_remote Z').comp (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos Bop.one_lt))) (fun r p g Y n b => by
      have mem (g) : Θ.field (A g) := gen.le (SubField.adjoin_self _ A g)
      have a := Class.pi _ fun a => Θ.field.perm_mem (p a) (mem (g a))
      rw [two a, one b, same, M.apply_eq N.toAbove (u' := φ ^ n) (by simp [pos]) a]
      exact (le_excess_lim_shrink dil pos W (N.apply_mem _ a) b).trans (le_excess_lim_shrink_pi_perm W (fun a => N.le (mem (g a))) p (fun a => h P F W (g a) n) _)) m X
  obtain ⟨C, c, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_test_atTop m (y X)).eventually_const_lt (sub_lt_self _ p))).exists
  rw [this, ey] at lt
  exact ⟨C, c, ((V.tendsto_test m _ c).eventually_const_le lt).mono fun _ => sub_le_iff_le_add.1⟩

end Tight
end

open SteinbergRankThree.Line.Stretch (marked)
open Fintype (card)
variable [SteinbergRankThree.Datum] {O : Origin} (S : O.Stretch)

variable {S} in
abbrev Tight.graphs {𝒱} (𝔊 : GroundField S 𝒱) (Y : O.L.Sub Unit) (j n : ℕ) : 𝔊.K.Sub Unit :=
  𝔊.leg O.codes.Θ.cover (O.codes.Θ.cover.act (Flow.line.real (Real.log ℓ) ^ n) (O.codes.Θ.cover.act (shrink _ j) Y))

theorem Tight.exists_joins {X : Maass.Legs.Marked ℚ O.L} {a : ℕ} {s D Y} (h : IsStep X a s D Y) (top : X a = ⊤) {pt : X.support → ℕ} (hpt : ∀ b, pt b = b.1) {ε : ℝ}
    (p : 0 < ε) (n : ℕ) : ∃ t : ℕ → RankTest S.L, (∃ H, ∀ j, Bdl (t j).2.2.2 ∧ ht (t j).2.2.2 ≤ H * (ℓ : ℝ)⁻¹ ^ j) ∧ ∀ᶠ x : Σ 𝒱, GroundField S 𝒱 in keeping S,
      (∀ j, ∃ s : Problem (Form x.2.K), s.Follows ε (graphs x.2 Y j)) ∧ ∀ 𝒥, Low x.2 𝒥 (fun _ : Unit => t) → (∀ j, Realisable (graphs x.2 Y j)) →
        ∀ {𝒦} (P : Power x.2.K 𝒦) (F : Fibre P) (W : ValuedProd 𝒥 _ _),
          Joins F W n ε (W.lim fun j => P.diag (graphs x.2 Y j n)) (W.lim fun j => generic F (graphs x.2 Y j)) := by
  obtain ⟨η, η0, design⟩ := exists_design (card X.support) p h.s_pos h.D_pos
  obtain ⟨γ, γ0, near⟩ := h.near (31 / η) (by positivity)
  obtain ⟨d, rfl, hδ, rfl, le, lo, hi⟩ := design γ γ0
  replace hi : d.D * d.β + (X.support.card + 1) * (d.η * d.β) < D + γ := by simpa only [Fintype.card_coe] using hi
  obtain ⟨H, fits⟩ := exists_fitsAt S top hpt
  let b (j : ℕ) : Design (card X.support) ε := { d with β := (ℓ : ℝ)⁻¹ ^ j * d.β, β_pos := mul_pos (scale_pos j) d.β_pos }
  choose t height fits using fun j => fits (D := (ℓ : ℝ)⁻¹ ^ j * D) (Y := O.codes.Θ.cover.act (shrink _ j) Y) (b j) (by
      have := h.act (shrink _ j)
      rwa [show Flow.line.exp (shrink _ j) = (ℓ : ℝ)⁻¹ ^ j by simp [shrink, Flow.exp, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (one_pos.trans Bop.one_lt)],
        mul_left_comm] at this)
    (mul_pos (scale_pos j) γ0) hδ η0 le (by simp only [b]; nlinarith [scale_pos j]) (by simp only [b]; nlinarith [scale_pos j]) fun q z =>
      (near S _ (mul_pos z (scale_pos j))).trans_eq' (by simp only [b]; congr 2 <;> ring)
  refine ⟨(t · n), ⟨2 * (d.D * ℓ ^ n * d.β) * H, fun j => (height j n).imp_right (·.trans_eq (by simp only [b]; ring))⟩,
    (eventually_countable_forall.2 fits).mono fun x fits => ⟨fun j => ?_, fun 𝒥 low real _ P F W => ?_⟩⟩
  · obtain ⟨c, r, θ, h, -⟩ := (fits j).exists_solves 0 one_pos
    exact ⟨_, h.follows.mono (by simpa [Problem.error] using (b j).small)⟩
  obtain ⟨C, z, low⟩ := low () _ d.δ_pos
  choose c r θ h depth using fun j => (fits j).exists_solves n (mul_pos z (scale_pos j))
  exact joins (N := Fin d.n) (δ := (card X.support + 4) * (2 * d.δ)) (κ := d.s / d.D * Maass.Legs.count (rational S.W) (marked S.Λ X) 1 (d.D / d.s)) F W h
    (low.mono fun j l => (depth j l).le) (by simpa using d.small) real

theorem exists_tight : ∃ (M : Type) (_ : Countable M) (t : M → ℕ → RankTest S.L), (∀ m, ∃ H, ∀ j, Bdl (t m j).2.2.2 ∧ ht (t m j).2.2.2 ≤ H * (ℓ : ℝ)⁻¹ ^ j) ∧
    ∀ᶠ x in keeping S, ∀ 𝒥 : Ultrafilter ℕ, (𝒥 : Filter ℕ) ≤ atTop → Low x.2 𝒥 t → ∀ {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} {φ}, x.2.Typical N φ →
      ∀ {𝒦} (s : Sheet N (x.2.leg N) φ 𝒦), s.FromLines → s.IsTight 𝒥 := by
  obtain ⟨X, a, G, _, A, top, nat, gen, step⟩ := Lines.exists_steps O
  choose pt hpt using fun b : X.support => nat b b.2
  choose _ _ step using step
  choose t height h using fun m : G × ℕ × ℕ => exists_joins S (step m.1) top hpt m.2.1.one_div_pos_of_nat m.2.2
  refine ⟨_, inferInstance, t, height, (eventually_countable_forall.2 h).mono fun x h 𝒥 free low Z N φ typ _ s lines =>
    isTight_of_joins (typ.toPPoint_leg (M := N)) typ.dilates typ.pos free gen fun P F W g n ε p => ?_⟩
  have real (j) : Realisable (graphs x.2 (A g) j) := fun ε p => let ⟨r, l⟩ := exists_nat_one_div_lt p; ((h (g, r, 0)).1 j).imp fun _ k => k.mono l.le
  obtain ⟨r, l⟩ := exists_nat_one_div_lt p
  have := ((h (g, r, n)).2 𝒥 (fun _ => low _) real P F W).mono l.le
  have m := (step g).mem
  have e (j : ℕ) : graphs x.2 (A g) j = fun n => x.2.leg N (N.act (φ ^ n) (N.act (shrink Z j) (A g))) := funext fun n => by
    rw [graphs, N.act.apply_apply _ _ (N.le m), O.codes.Θ.cover.act.apply_apply _ _ m, x.2.leg_theta O.codes.Θ.cover N (N.apply_mem _ m),
      O.codes.Θ.cover.apply_eq N.toAbove (u' := shrink Z j * φ ^ n) (by simp [shrink, typ.pos]) m]
  simp only [e] at this real
  simpa only [← fun j => leg_eq lines (N.apply_mem (shrink Z j) m) (real j) F, fun j => congrFun (e j) n] using this

end SteinbergForms.Sheets
