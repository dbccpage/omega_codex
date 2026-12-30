import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.JetFilling

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo] [F : Fence W]
  {D : Divisor (m + 1)} {X : Region L} {c : Fin 2 → Rim} {g : Geometry X.A c} {s : ℕ → SmallCircleFamily g} {w ρ lo hi θ : ℝ} {Q : ℕ × ℕ → ℕ} {S T : ℕ × ℕ → L.Fun}
  {u : Fin 2 × Bool → ℝ} {f f' : ℝ → ℝ} {p : Fin 2} {x : ℕ × ℕ → Bop K}
open ValuedField

variable (g W) in
def Geometry.core (Q : ℕ) : Set (Pt (m + 1)) := {z ∈ region X.A W Q | z.base ∈ X.A.set g.margin}

omit F [m.AtLeastTwo] in
theorem Geometry.inner_core (Q) : X.A.Inner g.margin W (g.core W Q) :=
  ⟨(interior_region Q).bounded.subset (sep_subset ..), 1 / (Q + 1), by positivity, fun _ h => ⟨h.2, h.1.1.2⟩⟩

omit [m.AtLeastTwo] in
theorem exists_nef (h : D ∈ poles W) : ∃ E ∈ poles W, D ≤ E ∧ E.deg = D.deg ⊔ 0 :=
  ⟨D + .std _ (D.deg ⊔ 0 - D.deg), by rw [Divisor.std_apply]; exact add_mem h (sum_mem fun _ _ => single_mem _ _ _),
    by rw [Divisor.std_apply]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => by simp), by simp⟩

theorem holds_mono {μ ν : ℝ} {r} (h : A.Holds μ r) (l : ν ≤ μ) : A.Holds ν r := ⟨h.1.trans (by simpa), fun x k => (h.2 x k).trans' (negPower_anti (sub_le_sub_left l _))⟩

theorem holds_shrink {μ t : ℝ} {ν : ℚ≥0} {r} (h : A.Holds μ r) (l : t + ν ≤ μ) : (shrink A ν).Holds t r := by
  classical
  exact ⟨h.1.trans (negPower_anti (by simp [shrink]; linarith)), Finset.forall_mem_image.2 fun x k => (h.2 x k).trans' (negPower_anti (by push_cast; linarith))⟩

omit [SteinbergRankThree.Datum] in
theorem corner_scale (p : 0 < ρ) (t) : corner (ρ * lo) (ρ * hi) (t / ρ) = corner lo hi t := by
  rw [corner, corner, ← zero_div ρ, min_div_div_right p.le, zero_div]; field_simp

variable (X s w) in
abbrev Spiked := FineListLimitData X (fun k => (s k).smallCircles) fun k => Sum.elim (fun _ => w) fun _ => w / (s k).M

namespace Spiked
variable (P : Spiked X s w)

def π (p : Fin 2 × Bool) : Bop P.pow.K := limitBoundedOperator _ (P.part fun k => (s k).kind p)

def side (p : Fin 2) (S : ℕ × ℕ → L.Fun) (i : ℕ × ℕ) : Bop K := P.part (fun k => (s k).kind (p, false)) i * P.read i (S i)

variable (W) in
def Sharp (Q : ℕ × ℕ → ℕ) (t : ℝ) (S : ℕ × ℕ → L.Fun) : Prop := ∀ᶠ i in P.𝒰, L.left P.scale (S i) = S i ∧ (S i).IsSection (g.core W (Q i)) (Q i + t)

theorem exists_sharp {E} (pE : E ∈ poles W) (pole : D ∈ poles W) (le : E ≤ D) (nef : 0 ≤ D.deg) (deg : ∀ k, D.deg k < w) (Q) {U : Set (Fin 2 × Bool → ℝ)} (fin : U.Finite)
    (thick : ∀ u ∈ U, ∀ p, g.mass u p < w) :
    ∃ S, (P.lim S).lattice = P.frame pE ∧ P.Within W D 0 S ∧ (∀ t, P.Sharp W Q t S) ∧ ∀ u ∈ U, ∀ v : ℕ × ℕ → Bop K, (∀ᶠ i in P.𝒰, Deep 0 (v i)) →
      (∀ p, Deep (u p) (P.π p * (P.lim S * limitBoundedOperator _ v))) →
        ∀ᶠ x in thins P.𝒰, ∀ᶠ i in P.𝒰, (op (v i * x i) • S i).IsBoundedByPow univ (g.core W (Q i)) fun z => pw (low z D + (s i.1).weight u z.base) := by
  have w0 := (nef 0).trans_lt (deg 0)
  have M0 (k) := (s k).pos
  have old := (P.exists_greatest pE).choose_spec.1
  unfold FineListLimitData.frame; generalize (P.exists_greatest pE).choose = T at old
  obtain ⟨y, H⟩ := Request.diag (l := P.𝒰.1) (P := fun (q : Request X.A W) i (y : Bop K × L.Fun) => Shrinks y.1 q.err ∧ Deep q.depth (P.read i y.2 - P.read i (T i) * y.1) ∧
      Good q D 0 y.2 ∧ L.left P.scale y.2 = y.2 ∧ y.2.IsSection (g.core W (Q i)) (Q i + q.depth) ∧ ∀ u ∈ U, ∀ v : Bop K, Deep 0 v →
        (∀ p, Deep (u p) (P.part (fun k => (s k).kind p) i * (P.read i y.2 * v))) →
          (op v • y.2).IsBoundedByPow univ (g.core W (Q i)) fun z => pw (low z D + (s i.1).weight u z.base - q.err)) fun q => by
    obtain ⟨μ, μ0, inner⟩ := q.interior.union (P.interior (W := W))
    obtain ⟨μ', p, collar, l, k⟩ := ((fin.eventually_all.2 fun u _ => SmallCircleFamily.eventually_abs_weight_le_near_edges (g := g) u (half_pos q.pos)).and
      ((eventually_le_nhds μ0).and (eventually_le_nhds g.pos))).exists_gt
    obtain ⟨ν, ν0, l'⟩ := exists_margin p
    have inside {Y} {a t : ℝ} (h : X.A.Inner a W Y) (l : t + ν ≤ a) := (inner_shrink ν t).2 (inner_mono h l)
    obtain ⟨Y, θ, y, ext⟩ := L.exists_extension (gauss m) Nat.AtLeastTwo.prop ν0 (hasPoles pole) nef (inside inner (l'.trans l)) q.depth q.pos
    filter_upwards [old ⟨Y, ⟨ν, ν0, by simpa using y⟩, θ, 1, one_pos⟩, P.long fun k => eventually_generic fun c _ => generic_dist _ c c.centre,
      P.eventually_read W, fin.eventually_all.2 fun u i => P.long fun k => into L (A := shrink X.A ν) (V := (s k).smallCircles) (β := (s k).charge u) (d := Sum.elim (fun _ => w) fun _ => w / (s k).M) ν0
        (fun c i => holds_shrink ((s k).holds c i) (by linarith)) pole nef (fun _ h => ((s k).charge_support u h).imp_right fun h y i => h y (set_anti _ ν0.le (by simpa using i)))
        (Sum.rec (fun _ => w0) fun _ => div_pos w0 (Nat.cast_pos.2 (M0 k))) deg (Finset.forall_mem_map.2 fun a _ => ((s k).mass_smallCircle_eq_div u a.1 a.2).trans_lt
          (div_lt_div_of_pos_right (thick u i _) (Nat.cast_pos.2 (M0 k)))) (half_pos q.pos) (∑ i, g.hi u i * g.const i - q.err / 2) 0] with i old generic small into
    choose! Y' θ' y' into using fun u k => into u k _ (inside (g.inner_core (Q i)) (by linarith))
    obtain ⟨t, ⟨t₁, t₂⟩, t₃⟩ := (((eventually_ge_atTop q.depth).and (eventually_ge_atTop (Q i + q.depth))).and (fin.eventually_all.2 fun u _ => eventually_ge_atTop (θ' u))).exists
    obtain ⟨x, S, sx, sec, bound, near⟩ := ext _ old.1 (coarseBound_zero_eq_gauss_bound ▸ (old.widen pE pole le le_rfl).2) _ (Grids.inner_union (Grids.inner_union (inside inner (by linarith))
      (inside (g.inner_core (Q i)) (by linarith))) (fin.toFinset.sup_induction Grids.inner_empty (fun _ a _ => Grids.inner_union a) fun u k => y' u (fin.mem_toFinset.1 k))) t
    have n := deep_zero_iff.1 P.proj_scale.1.deep; have o := P.proj_scale.2.1
    replace sec := (Stable.isSection ..).left sec o n; replace bound := (Stable.le ..).left bound o n
    have cut : L.left P.scale (L.left P.scale S) = L.left P.scale S := by rw [← Module.End.mul_apply, ← left_mul o o, P.proj_scale.1.idem]
    refine ⟨(x, L.left P.scale S), sx, ?_, ⟨sec.mono (by grind) t₁, coarseBound_zero_eq_gauss_bound ▸ bound.onto (by grind)⟩, cut, sec.mono (by grind) t₂, fun u k v d read => ?_⟩
    · simpa [FineListLimitData.read, Jet.read_scale, Finset.sum_mul] using small _ _ (near.onto subset_union_right)
    have sub := (Finset.le_sup (f := Y') (fin.mem_toFinset.2 k)).trans (subset_union_right (s := q.set ∪ P.zone W ∪ g.core W (Q i)))
    replace bound := (Stable.le ..).smul ((bound.onto sub le_rfl).weaken (w := fun z => pw (low z D + 0)) fun z j => by simp [bound_inner (y' u k) pole j]) (deep_zero_iff.1 d)
    have := q.pos
    refine (into u k (P.jets i) _ (by simp only [map_smul, cut]) ((Stable.isSection ..).smul (sec.mono sub (t₃ u k)) (deep_zero_iff.1 d)) bound
      ((bound.onto (sep_subset ..)).weaken fun z j => negPower_anti ?_) fun j => ?_).weaken fun _ _ => negPower_anti (by unfold SmallCircleFamily.weight; linarith)
    · have := abs_le.1 (collar u k (s i.1) z.base ⟨set_anti _ ν0.le (by simpa using ((y' u k).2.choose_spec.2 j.1).1), fun h => j.2 (by simpa using set_anti _ l' h)⟩)
      unfold SmallCircleFamily.weight at this; linarith
    obtain ⟨⟨p, a⟩, -, e : (s i.1).rim p a = (P.list i).rim j⟩ := Finset.mem_map.1 ((P.list i).node j).1.2
    have := (s i.1).weight_on_smallCircle u (i := p.1) (p := p.2) (j := a) (y := ((P.list i).point j).2.base) (by simpa [← e, Rim.size] using! generic j _ ((P.list i).point_mem j).2)
    exact (P.deep_jet (s := fun k => (s k).kind p) (by simp [← e]) (by rw [map_smul]; exact read p)).mono (by unfold SmallCircleFamily.weight at this; linarith)
  have w : P.Within W D 0 (y · |>.2) := fun q => (H q).mono fun _ ⟨_, l, h⟩ => h.2.2.1.mono l
  have thin : Thin P.𝒰.1 (y · |>.1) := fun ε p => (H (P.interior.ask 0 ε)).mono fun _ ⟨_, l, h⟩ => h.1.mono l.2.2
  have := limited (w.deep pole); have := limited (old.deep pE); have := limited thin.deep
  refine ⟨_, ?_, w, fun t => (H (P.interior.ask t)).mono fun _ ⟨_, l, _, _, _, a, b, _⟩ => ⟨a, b.mono le_rfl (add_le_add_right l.2.1 _)⟩, fun u k v d read => ?_⟩
  · rw [← thin.lattice_mul P.pow (P.lim T), FineListLimitData.lim, FineListLimitData.lim, ← limitBoundedOperator_mul P.pow]
    refine congrArg _ (sub_eq_zero.1 ?_)
    rw [← limitBoundedOperator_sub P.pow]
    exact (limitBoundedOperator_eq_zero_iff P.pow (by fun_prop)).2 fun t => tendsto_const_nhds.congr' ((H (P.interior.ask t)).mono fun _ ⟨_, l, h⟩ => (h.2.1.mono l.2.1).len.symm)
  have := limited d
  obtain ⟨x, tx, deep⟩ := exists_thin (eventually_all.2 fun p => eventually_deep P.pow (t := u p) (a := fun i => P.part (fun k => (s k).kind p) i * (P.read i (y i).2 * v i))
    (by fun_prop) (by rw [limitBoundedOperator_mul P.pow, limitBoundedOperator_mul P.pow]; exact read p))
  refine eventually_thins (P := fun i x => (op (v i * x) • (y i).2).IsBoundedByPow univ (g.core W (Q i)) fun z => pw (low z D + (s i.1).weight u z.base))
    (fun _ _ _ h l => by simpa [mul_smul] using (Stable.le ..).smul h l) fun ε p => ?_
  filter_upwards [H (P.interior.ask 0 (ε / 2)), eventually_all.2 deep, tx _ (half_pos p), d] with i ⟨q, l, h⟩ deep sx d
  refine ⟨_, add_halves ε ▸ sx.mul (.power (half_pos p).le), ?_⟩
  rw [← mul_assoc, op_mul, mul_smul]
  exact (h.2.2.2.2.2 u k _ (d.mul (deep_zero_iff.2 sx.norm_le)) (by simpa only [mul_assoc] using deep)).shift (.power _) fun _ _ => by
    linarith [show q.err ≤ ε / 2 from l.2.2]

variable (W D Q p ρ f) in
structure Profile (S : ℕ × ℕ → L.Fun) : Prop where
  sharp (t) : P.Sharp W Q t S
  limited : Limited P.𝒰 (P.side p S)
  le : ∀ᶠ i in P.𝒰, ∀ j, (S i).IsBoundedByPow univ {z ∈ g.core W (Q i) | z.base ∈ circleNeighbourhood ((s i.1).rim (p, false) j) (ρ * (s i.1).M)}
    fun z => pw (low z D + f (inward ((s i.1).rim (p, false) j) z.base / (s i.1).M))

theorem exists_quality (pole : D ∈ poles W) (nef : 0 ≤ D.deg) (le : lo ≤ hi) (pos : 0 < θ) {ρ : ℚ} (mem : (ρ : ℝ) ∈ Ioc 0 1) {ε} (e : 0 < ε) (p) : ∃ Q, ∀ S,
    P.Profile W D ρ Q (corner lo hi) p S → (limitBoundedOperator P.pow (P.side p S)).len θ ≤ θ * (P.unit * (D.volume * (hi - lo + 2 * θ / ρ))) + ε := by
  obtain ⟨ρ0, ρ1⟩ := mem
  obtain ⟨η, η0, small⟩ := (((show Continuous fun η => (θ + η) * (P.unit * (((D.deg 0 + η) * (D.deg 1 + η)) ^ m * (hi - lo + 2 * (θ + η) / ρ + η))) by
    fun_prop).tendsto 0).eventually_le_const (u := θ * (P.unit * (D.volume * (hi - lo + 2 * θ / ρ))) + ε) (by simpa [Divisor.volume, show ∀ k, 0 ≤ D.deg k from nef])).exists_gt
  let Y (k j) := {z ∈ P.zone W | ‖z.base - (s k).centre p j‖₊ = pw ((s k).rim (p, false) j).depth}
  have M0 (k) : (0 : ℝ) < (s k).M := Nat.cast_pos.2 (s k).pos
  have thin (k) : ((ρ * (s k).M : ℚ) : ℝ) ≤ (s k).M := by push_cast; exact mul_le_of_le_one_left (M0 k).le ρ1
  have inside {k j y} (h : y ∈ circleNeighbourhood ((s k).rim (p, false) j) (ρ * (s k).M : ℚ)) := ((s k).near ((s k).nnnorm_sub_centre_lt_of_mem_annulus (circleNeighbourhood_mono _ (thin k) h))).1
  choose Y' t y sub short using fun k j => exists_short L (A := X.A) (c := (s k).rim (p, false) j) (r := ρ * (s k).M) (Y := Y k j) (w := (D.deg · + η))
    (v := (hi - lo + 2 * (θ + η) / ρ + η) / (s k).M) (by push_cast; exact mul_pos ρ0 (M0 k)) (Rat.cast_lt.1 ((thin k).trans_lt (by
      linarith [(s k).lt_depth (p, false) j, Rat.cast_pos (K := ℝ) |>.2 (c p).pos]))) ⟨holds_mono ((s k).holds _ ((s k).smallCircle_mem ..)) g.pos.le, set_anti _ g.pos.le ((s k).centre_mem ..)⟩
    (fun _ h => set_anti _ g.pos.le (inside h)) pole nef (by simpa) (mul_le_mul_of_nonneg_left le ρ0.le) (add_pos pos η0) (lt_add_of_pos_right θ η0)
    (by have := M0 k; push_cast; field_simp; nlinarith) (P.interior.bounded.subset (sep_subset ..)) (fun _ h => ⟨h.2, h.1.2⟩) P.proj_scale.1 P.proj_scale.2.1
  choose Q big using fun k => (eventually_all.2 fun j => (Interior.ask (A := X.A) (W := W) ⟨_, g.pos, (y k j).imp_right (·.imp fun _ => .imp_right fun l z i =>
    ⟨inside (sub k j z i), (l i).2⟩)⟩ (t k j)).le_nth).exists
  refine ⟨(Q ·.1), fun S h => len_lim_le _ h.limited ?_⟩
  filter_upwards [h.sharp 0, h.le, P.eventually_zone W, P.long fun k => eventually_generic fun c _ => generic_dist _ c c.centre] with i ⟨cut, sec⟩ bound zone generic
  have core (j) : Y' i.1 j ⊆ g.core W (Q i.1) := fun z k => ⟨(big _ j).1 k, inside (sub _ j z k)⟩
  obtain ⟨x, sx, deep⟩ := shrinks_all .univ (P := fun j x => (op x • S i).IsBoundedByPow univ (Y i.1 j) fun _ => pw θ) (fun _ _ _ h l => by simpa [mul_smul] using (Stable.le ..).smul h l)
    fun j _ => short i.1 j _ cut (sec.mono (core j) (by simpa using! (big _ j).2.1)) (((bound j).onto fun z k => ⟨core j k, by simpa using sub _ j z k⟩).weaken fun _ _ => by
      rw [← corner_scale ρ0]; simp [div_div, mul_comm])
  have : Deep θ (P.side p S i * x) := by
    rw [side, mul_assoc, show P.read i (S i) * x = P.read i (op x • S i) by simp, P.part_read]
    refine .sum fun j _ => ?_
    unfold indicator; split; swap; exact .zero
    obtain ⟨a, -, e : (s i.1).rim _ a = _⟩ := Finset.mem_map.1 ‹(P.list i).rim j ∈ (s i.1).kind (p, false)›
    exact deep_iff_nnnorm_le_power.2 ((P.jets i j).le ((deep a (by simp)).onto fun z k => ⟨(zone j).1 k.1, by simpa [← e, Rim.size] using! generic j z k.1⟩))
  refine (len_mono_right _ (Bop.deep_iff.1 this) (lattice_mul (P.side p S i) x ▸ sx.within.act _)).trans ?_
  rw [lattice_mul]
  exact (len_act_le _ _ _ sx.within).trans (sx.len_le.trans (small.trans_eq' (by have := M0 i.1; simp [FineListLimitData.unit]; field_simp)))

end Spiked
end SteinbergForms.Filling.Stokes
