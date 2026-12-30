import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.Subnorm
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.FractionPlurisubharmonicity
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.EqualMass
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.DivisorWeights

noncomputable section
namespace SteinbergForms.Filling.Chow
open SteinbergRankThree.Half (Cl)
open Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential Cells
open SteinbergRankThree.Datum (ℓ)
open Local (margin)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {n m : ℕ} [NeZero n] {B U V T : Set (Pt n)}

theorem around_mono (l : U ⊆ V) : around U ≤ around V := map_mono (close_mono l)

theorem bounded_sUnion {𝒜 : Set (Set (Pt n))} (f : 𝒜.Finite) (h : ∀ V ∈ 𝒜, Bounded V) : Bounded (⋃₀ 𝒜) := by
  induction 𝒜, f using Finite.induction_on with
  | empty => exact ⟨0, one_pos, 1, one_pos, by simp⟩
  | insert _ _ k => rw [forall_mem_insert] at h; exact sUnion_insert .. ▸ h.1.union (k h.2)

theorem fine_around {P : Set (Pt n) → Prop} (h : ∀ᶠ V in fine B, P V) : ∀ᶠ V in fine B, ∃ U ∈ around V, P U := by
  obtain ⟨N, i, h⟩ := fine_iff.1 h
  suffices ∃ M ∈ close B, ∀ x ∈ B, ∀ V, (∀ z ∈ V, (x, z) ∈ M) → ∀ᶠ z in around V, (x, z) ∈ N from
    fine_iff.2 (this.imp fun _ => .imp_right fun k x m V l => ⟨_, k x m V l, h x m _ fun _ => id⟩)
  clear h
  refine close_induction (P := fun N => ∃ M ∈ close B, ∀ x ∈ B, ∀ V, (∀ z ∈ V, (x, z) ∈ M) → ∀ᶠ z in around V, (x, z) ∈ N) i ⟨_, univ_mem, by simp⟩
    (fun _ _ ⟨_, a, h⟩ ⟨_, b, k⟩ => ⟨_, inter_mem a b, fun x m V l => (h x m V fun z i => (l z i).1).and (k x m V fun z i => (l z i).2)⟩)
    (fun _ _ ⟨_, a, h⟩ k => ⟨_, a, fun x m V l => (h x m V l).mono fun _ i => k _ i m⟩) fun s g e a b l => ?_
  obtain ⟨c, p, q⟩ := exists_between l
  refine ⟨_, (close_poly e p).and (close_poly e q), fun x _ V l => .and ?_ ?_⟩
  · exact (eventually_imp_distrib_left (p := ‖g x‖₊ ≤ a)).2 fun o => (Slow.poly e).lt (fun z m => ((l z m).1.1 o).le) q
  obtain o | o := lt_or_ge ‖g x‖₊ b; · exact .of_forall fun _ _ => o
  exact ((Slow.poly e).gt (fun z m => le_of_not_ge fun h => ((l z m).2.2 h).not_ge o) p).mono fun _ h k => (h.not_ge k).elim

variable (V) in
def OnChart (b : GL (Fin n) ℚ_[ℓ]) : Prop := ∃ j, ∃ c > 0, ∀ z ∈ V, c ≤ margin j (z.translate b)

theorem fine_large {ρ : ℕ → Pt n → ℝ} (slow : ∀ j, Slow B (ρ j)) (h : ∀ 𝒰 : Ultrafilter (Pt n), B ∈ 𝒰 → ∃ j, ∃ c > 0, ∀ᶠ z in 𝒰, c ≤ ρ j z) :
    ∀ᶠ V in fine B, ∃ j, ∃ c > 0, ∀ z ∈ V, c ≤ ρ j z := by
  suffices Bᶜ ∈ ⨅ (p : ℕ × ℝ) (_ : 0 < p.2), 𝓟 {z | p.2 ≤ ρ p.1 z}ᶜ by
    obtain ⟨s, f, k, l⟩ := mem_biInf_principal.1 this
    refine (fine_of (f.eventually_all.2 fun p m => (slow p.1).stays (half_lt_self (k p m)))).mono fun V ⟨x, m, e⟩ => ?_
    obtain ⟨p, i, c⟩ : ∃ p ∈ s, p.2 ≤ ρ p.1 x := by_contra fun o => l (mem_iInter₂.2 fun p i c => o ⟨p, i, c⟩) m
    exact ⟨p.1, _, half_pos (k p i), fun z m => le_of_not_ge fun h => ((e z m p i).2 h).not_ge c⟩
  refine mem_iff_ultrafilter.2 fun 𝒰 l => 𝒰.compl_mem_iff_notMem.2 fun m => ?_
  obtain ⟨j, c, p, k⟩ := h 𝒰 m
  exact 𝒰.compl_notMem_iff.2 k (le_principal_iff.1 (l.trans (iInf₂_le (j, c) p)))

theorem slow_abs {ρ} (o : V ∈ around B) (A : Affinoid V) (h : Local.IsAbs (Local.ring (Cells.integral V)) V ρ) (q : ∀ z, 0 ≤ ρ z) : Slow B ρ := .of_abs o fun ε p => by
  obtain ⟨g, i, e⟩ := h.exists_mem p
  refine ⟨g, (regular_integral V).le (ring_le_regular (moving_integral A).saturated.le i), fun z m => abs_le.2 ?_⟩
  have a := (le_max_left ..).trans ((e z m).trans_le (max_le_add_of_nonneg (q z) p.le))
  have b := (le_max_left ..).trans ((e z m).ge.trans (max_le_add_of_nonneg (norm_nonneg _) p.le))
  constructor <;> linarith

theorem fine_margin (h : Bounded B) (b) : ∀ᶠ V in fine B, OnChart V b := by
  obtain ⟨Ω, o, A⟩ := around_bounded h
  refine fine_large (ρ := fun j z => margin j (z.translate b.1))
    (fun j => slow_abs o A (by simpa only [id] using ((moving_integral A).translate b).abs_margin j) fun _ => Local.margin_nonneg ..) fun 𝒰 m => ?_
  obtain ⟨j, k⟩ := ((h.tame.translate b.det_ne_zero).finite_margin (𝒰 := 𝒰.map _) (image_mem_map m)).exists
  obtain ⟨c, k, p⟩ := (k.and self_mem_nhdsWithin).exists
  exact ⟨j, c, p, by rwa [Ultrafilter.coe_map, eventually_map] at k⟩

variable (V) in
structure Plain : Prop where
  affinoid : Affinoid V
  factor (k) : ∃ i, Above V (·.factor k i)
  chart : OnChart V 1

theorem OnChart.subset {b} : OnChart V b → U ⊆ V → OnChart U b | ⟨j, c, p, h⟩, l => ⟨j, c, p, fun z m => h z (l m)⟩

theorem exists_plain (h : Bounded B) (b) : ∃ 𝒜 : Set (Set (Pt n)), 𝒜.Finite ∧ (∀ U ∈ 𝒜, Plain U ∧ OnChart U b) ∧ ∀ᶠ V in fine B, ∃ U ∈ 𝒜, U ∈ around V := by
  obtain ⟨𝒜, f, p, -, k⟩ := exists_cover h ((eventually_all.2 (fine_factor h)).and ((fine_margin h 1).and (fine_margin h b)))
  exact ⟨𝒜, f, fun U m => let ⟨a, b, c, d⟩ := p U m; ⟨⟨a, b, c⟩, d⟩, (fine_around k).mono fun _ ⟨_, a, U, m, l⟩ => ⟨U, m, mem_of_superset a l⟩⟩

theorem Plain.eventually_pieces {G : Type} [Group G] [TopologicalSpace G] [MeasureTheory.MeasureSpace G] (h : Plain V) (P : CellParameters G) :
    ∀ᶠ S in thin, ∀ D : Discs S, HasPieces P D V := by
  obtain ⟨j, c, p, l⟩ := h.chart
  rw [thin_iff]
  filter_upwards [eventually_cuts h.affinoid.bounded.tame p (j := j) (by simpa using l), shell_small h.affinoid.bounded.tame P.radius_pos] with a ⟨c⟩ small
  obtain ⟨C, inside⟩ := c.eventually_piece.exists
  filter_upwards [eventually_le_div P.loss_pos C] with η ⟨p, u⟩
  filter_upwards [tendsto_wide.eventually (c.mem_shell ((P.depth - P.loss) / η)), eventually_ge_atTop c.M] with M sh big D
  obtain ⟨t, e⟩ := SteinbergRankThree.Bop.exists_rpow D.inner_pos
  have q : 0 < (P.depth - P.loss) / η := div_pos (by linarith [P.loss_le, P.loss_pos]) p
  have base {x : ℝ} : x * ℓ ^ M ≤ (ℓ : ℝ) ^ (-(t - M)) ↔ x ≤ D.inner := by rw [mul_pow_le, sub_add_cancel, e]
  refine ⟨Option (Eqn n), inferInstance, _, _, (Option.elim · (t - M) fun _ : Eqn n => (P.depth - P.loss) / η), c.family h.affinoid big, Option.forall.2 ⟨?_, fun _ => q⟩, fun y m =>
    ⟨fun z i => small y m 0 z i.1, fun z i => (inside y m 0 le_rfl z (antitone_shell _ _ (by simpa) i.1)).2 M _ (i.2.trans D.outer_le), fun z i => ?_, fun z i =>
      ⟨sh y m z i.1.1 ((base.1 (i.2 none)).trans D.inner_lt.le) _ le_rfl fun j => i.2 (some j), base.1 (i.2 none)⟩⟩⟩
  · exact sub_pos.2 (neg_lt_neg_iff.1 ((Real.rpow_lt_rpow_left_iff Local.Lengths.ell_gt).1 (e.trans_lt D.inner_lt)))
  obtain ⟨a, b⟩ := inside y m _ q.le z (antitone_shell _ _ (by rw [sub_div]; linarith) i.1)
  exact ⟨b M _ (i.2.trans D.inner_lt.le), Option.forall.2 ⟨base.2 i.2, a⟩⟩

variable (V) in
def affinoidFilter : Filter (Pt n) := ⨅ (Ω) (_ : Affinoid Ω ∧ V ⊆ Ω), 𝓟 Ω

theorem mem_affinoidFilter (a : Affinoid U) (l : V ⊆ U) (k : U ⊆ T) : T ∈ affinoidFilter V := mem_iInf_of_mem U (mem_iInf_of_mem ⟨a, l⟩ k)

theorem eventually_leading {f} (a : Affinoid U) (l : V ⊆ U) (h : Leading U f) {s t : ℝ≥0} (o : s < t) :
    ((∀ z ∈ V, ‖f z‖₊ ≤ s) → ∀ᶠ z in affinoidFilter V, ‖f z‖₊ ≤ t) ∧ ((∀ z ∈ V, t ≤ ‖f z‖₊) → ∀ᶠ z in affinoidFilter V, s ≤ ‖f z‖₊) := by
  obtain ⟨⟨q, x, y⟩, r, lt, h⟩ := And.intro (exists_btwn o) h
  obtain ⟨g, an, e⟩ := h _ (half_pos (negPower_pos q))
  have := half_lt_self (negPower_pos q)
  replace e (z m) := max_eq_of_near lt (e z m); simp only [show ∀ x : Cl, ‖toC x‖₊ = ‖x‖₊ by simp [← NNReal.coe_inj]] at e
  exact ⟨fun k => mem_affinoidFilter (affinoid_le a an q) (fun z m => ⟨l m, by have := e z (l m); have := k z m; grind⟩) fun z ⟨m, _⟩ => by have := e z m; grind,
    fun k => mem_affinoidFilter (affinoid_ge a an q) (fun z m => ⟨l m, by have := e z (l m); have := k z m; grind⟩) fun z ⟨m, _⟩ => by have := e z m; grind⟩

theorem leading_dist (h : Bounded U) (y) : ∃ f, Leading U f ∧ ∀ z, ‖f z‖₊ = ‖z.base - y‖₊ := ⟨_, h.leading_coord y, by simp⟩

theorem Plain.exists_zone (h : Plain U) (A : Leaf.Annulus) (W) {μ ν : ℝ} (l : ν < μ) {c} (p : 0 < c) : ∃ Ω ⊆ U, Plain Ω ∧ U ∩ A.zone μ W c ⊆ Ω ∧ A.Inner ν W Ω := by
  have b := h.affinoid.bounded
  have key {f} (a : Leading U f) {s t} (o : s < t) := eventually_leading (V := U ∩ A.zone μ W c) h.affinoid inter_subset_left a o
  have inside : U ∈ affinoidFilter (U ∩ A.zone μ W c) := mem_iInf_of_mem _ (mem_iInf_of_mem ⟨h.affinoid, inter_subset_left⟩ (mem_principal_self U))
  choose f a e using leading_dist b
  obtain ⟨d, walls, q⟩ := ((W.eventually_all.2 fun l m => show ∀ᶠ d in 𝓝[>] 0, ∀ᶠ z in affinoidFilter (U ∩ A.zone μ W c), d ≤ z.wall l.1 l.2 by
    obtain ⟨i, r, q, lo⟩ := h.factor l.1
    obtain ⟨C, o, hi⟩ := (b.gens_factor l.1 i).exists_le
    have e (z) (m : z ∈ U) := (z.leg_column (b.log_ne m) l.1 i (algebraMap _ _ ∘ l.2)).trans congr($((z.wall_eq (b.log_ne m) l.1 l.2).symm) * _)
    filter_upwards [Ioo_mem_nhdsGT (div_pos (half_pos (mul_pos p q)) o)] with d k
    filter_upwards [inside, (key (b.leading_column l.1 i (algebraMap _ _ ∘ l.2)) (half_lt_self (mul_pos p q))).2 fun z j => by
      simpa [e z j.1] using mul_le_mul' (j.2.2 l m) (lo z j.1)] with z m t
    exact k.2.le.trans ((div_le_iff₀ o).2 (t.trans (by simp [e z m]; gcongr; exact hi z m)))).and self_mem_nhdsWithin).exists
  have base : ∀ᶠ z in affinoidFilter (U ∩ A.zone μ W c), z.base ∈ A.set ν := by
    simp only [Leaf.Annulus.set, mem_ofPred_eq, ← e]
    exact ((key (a _) (powNeg_lt_powNeg_iff.2 (by linarith))).1 fun z m => (e ..).trans_le m.2.1.1).and
      (A.holes.eventually_all.2 fun y i => (key (a _) (powNeg_lt_powNeg_iff.2 (by linarith))).2 fun z m => (m.2.1.2 y i).trans (e ..).ge)
  obtain ⟨Ω, ⟨a, i⟩, s⟩ := (hasBasis_biInf_principal' (p := fun Ω => Affinoid Ω ∧ U ∩ A.zone μ W c ⊆ Ω) (s := fun Ω => Ω)
    (fun _ a _ b => ⟨_, ⟨a.1.inter b.1, subset_inter a.2 b.2⟩, inter_subset_left, inter_subset_right⟩)
    ⟨U, h.affinoid, inter_subset_left⟩).mem_iff.1 (inter_mem inside (base.and (W.eventually_all.2 walls)))
  rw [subset_inter_iff] at s
  exact ⟨Ω, s.1, ⟨a, fun k => (h.factor k).imp fun _ h => h.subset s.1, h.chart.subset s.1⟩, i, a.bounded, d, q, s.2⟩

theorem Plain.isWeight_wall (h : Plain U) {k l} (a : Above U (·.wall k l)) : IsWeight U fun z => -lg (z.wall k l) := by
  have b := h.affinoid.bounded
  obtain ⟨i, p⟩ := h.factor k
  have e (z) (m : z ∈ U) := (z.leg_column (b.log_ne m) k i (algebraMap _ _ ∘ l)).trans congr($((z.wall_eq (b.log_ne m) k l).symm) * _)
  have f := b.leading_column k i (algebraMap _ _ ∘ l)
  obtain ⟨C, o, hi⟩ := f.exists_le
  have ab := (a.mul p).mono (w := fun z => ‖(z.side k).sharp ((algebraMap _ _ ∘ l) ⬝ᵥ z.column k i)‖₊) fun z m => by simp [e z m]
  have above := p.mul (w := fun z => ‖((z.side k).sharp ((algebraMap _ _ ∘ l) ⬝ᵥ z.column k i))⁻¹‖₊)
    ⟨C⁻¹, inv_pos.2 o, fun z m => by simpa only [nnnorm_inv] using inv_anti₀ (ab.pos m) (hi z m)⟩
  obtain ⟨s, g⟩ := ((Gens.mul' (fun _ _ => Leading.mul) (b.gens_factor k i) (.single (f.inv ab))).nef above).exists
  exact (IsWeight.of_nef g above).congr fun z m => by simp [e z m, (p.pos m).ne']

theorem isWeight_size (b : Bounded U) (c : Rim) : IsWeight U fun z => lg (c.size z.base) := by
  obtain ⟨f, a, e⟩ := leading_dist b c.centre
  have p : Above U (c.size ·.base) := ⟨_, negPower_pos _, fun _ _ => le_sup_right⟩
  exact .of_nef ((((Gens.single a).sup (.single (.const (toC (scalar c.depth))))).congr fun z _ => by simp [e, Rim.size]).nef p).exists.choose_spec p

end SteinbergForms.Filling.Chow
