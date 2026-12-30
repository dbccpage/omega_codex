import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Main

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand Grand.Mirror GaussianFoundations.Galois Maass Filter Topology Finset 𝔸 Matrix FormsAsCovers.Blur.Gauss
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (lin)
open GaussianFoundations.Integers (constants)
open QuaternionForms (VField)
open FormsAsCovers.Blur.Contact (red mirror)
open FormsAsCovers.Blur.Dense (legFunctions)
open FormsAsCovers.Blur.True (special)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι I : Type} [Finite ι] {𝒰 : Ultrafilter I} {X : (Sht (matrices L) n).Sub ι} {f : FarPoint n → L.Sub ι}

variable (𝒰) in
def Tends (Y : I → L.Sub ι) (Z : (FieldUltrapower 𝒰 L).Sub ι) : Prop := ∃ Y' : I → L.Sub ι, HasLim Y' ∧ ulim 𝒰 Y' = Z ∧ Tendsto (fun i => dist (Y' i) (Y i)) 𝒰 (𝓝 0)

omit [Arith L] in
theorem tends_ultralimit (Y : I → L.Sub ι) [HasLim Y] : Tends 𝒰 Y (ulim 𝒰 Y) := ⟨Y, ‹_›, rfl, by simp [tendsto_const_nhds]⟩

variable (L 𝒰) in
abbrev Gen (T : I → FarModel L n) : Prop := IsGeneric (matrices L) (.ulim 𝒰 fun _ => (constants L).incl) fun w l => ulim 𝒰 (T · w l)

section
variable {x x' : I → FarPoint n} {ξ : I → ℝ} (t : Tendsto x 𝒰 (generic (matrices L) n))
include t

omit [NeZero n] in
theorem gen_of_tendsto (ξ : I → ℝ) : Gen L 𝒰 fun i => ((x i).model (matrices L)).scale (ξ i) := fun e =>
  tendsto_nhds_unique (Contact.tendsto_value ..) (((tendsto_count _ e).comp t).congr fun _ => FarPoint.sameCounts_scale _ _ _ e |>.symm)

theorem tends_values (h : Gen L 𝒰 fun i => ((x i).model (matrices L)).scale (ξ i)) (v : Sht.HasValues X f) : Tends 𝒰 (fun i => frob L (ξ i) (f (x i))) (h.emb X) := by
  obtain ⟨Y, _, eq⟩ := exists_ultralimit_eq (h.emb X)
  refine ⟨Y, ‹_›, eq, tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le dist_nonneg, fun ε p => ?_⟩⟩
  obtain ⟨e, small⟩ := Sht.exists_gap_lt X (half_pos p)
  have a : Tendsto (fun i => e.gap (constants L).incl (((x i).model (matrices L)).scale (ξ i)) (Y i)) 𝒰 (𝓝 (Sht.gap X e)) := by
    rw [← h.gap_emb, ← eq]; exact Contact.tendsto_gap ..
  filter_upwards [a.eventually_lt_const small, ((v.tendsto e).comp t).eventually_lt_const small] with i a b
  grw [e.dist_le_gap (constants L).incl (((x i).model (matrices L)).scale (ξ i)), v.gap_frob]
  exact (add_lt_add a b).trans_eq (add_halves ε)

theorem emb_eq_of_lattice (t' : Tendsto x' 𝒰 (generic (matrices L) n)) (e : ∀ i, (x i).g = (x' i).g) (h : Gen L 𝒰 fun i => ((x i).model (matrices L)).scale (ξ i))
    (h' : Gen L 𝒰 fun i => ((x' i).model (matrices L)).scale (ξ i)) (m : legFunctions _ n X) : h.emb X = h'.emb X := by
  obtain ⟨f, v, -⟩ := Sht.exists_values X
  obtain ⟨Y, _, u, a⟩ := tends_values t h v; obtain ⟨Y', _, u', a'⟩ := tends_values t' h' v
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨S, s, near⟩ := Dense.dist_values_le m v (half_pos p)
  rw [← u, ← u']
  refine dist_ultralimit_le ?_
  filter_upwards [t.eventually_mem s, t'.eventually_mem s, t'.eventually (eventually_isLinear _), (a.add a').eventually_le_const (u := ε / 2) (by simpa)] with i a b lin l
  obtain ⟨δ, lin⟩ := lin.1.exists_linear
  obtain ⟨A, r⟩ := exists_restrictScalarsGL_eq lin
  have := near _ a _ b (δ := δ) (A := A) (by rw [e, r]) r.symm
  rw [dist_self, ← (frob L (ξ i)).dist_eq (v.mem _) (v.mem _)] at this
  grw [dist_triangle4 _ (frob L (ξ i) (f (x i))) (frob L (ξ i) (f (x' i))), dist_comm _ (Y' i)]; linarith
end

theorem legFunctions_mirror (m : legFunctions _ n X) : legFunctions _ n (mirror L n X) := Dense.legFunctions_iff.2 fun γ => by
  obtain ⟨δ, e⟩ : ∃ δ : GL _ (Fld n), δ.1 = γ⁻¹.1ᵀ := (isUnit_transpose _).2 γ⁻¹.isUnit
  have dual : resGL n (RamanujanBound.Cusp.global γ) = inverseTransposeOverField (resGL n (RamanujanBound.Cusp.global δ)) := restrictScalarsGL_dual <| by
    have : γ.1 = δ⁻¹.1ᵀ := by simp [e, transpose_nonsing_inv]
    rw [← map_inv]; ext : 1; exact congrArg (algebraMap _ _) (congrFun₂ this _ _)
  have one : absDet (resGL n (RamanujanBound.Cusp.global δ)) = 1 := by rw [restrictScalarsGL_global, absDet_rationalGL]
  simpa [Dense.legFunctions_iff.1 m, one, ← dual] using (Contact.mirror_act X (restrictScalarsGL_mem n (RamanujanBound.Cusp.global δ))).symm

omit [NeZero n] in
theorem isClosed_special : IsClosed (special n : Set (GL (Fin n) 𝔸)) :=
  (isClosedEmbedding_restrictScalarsGL n).isClosedMap _ (isClosed_singleton.preimage GeneralLinearGroup.continuous_det)

variable (L n) in
structure Datum where
  p : Nat.Primes
  v : Spot (matrices L) p
  y : FarPoint n
  ξ : ℝ
  T : FarModel L n
  on (w l) : On (levels (matrices L)).sites (T w l)

abbrev Datum.read (z : Datum L n) (f : FarPoint n → L.Sub ι) : L.Sub ι := frob L z.ξ (f z.y)

instance (z : I → Datum L n) (w l) : HasLim fun i => (z i).T w l := .of_on (levels (matrices L)).finite.countable fun i => (z i).on w l

abbrev datum {p} {𝕜 : Residue (matrices L) p} {y x : Centre n 𝕜} {v} (D : Disc y v) (D' : Disc x v) : Datum L n :=
  ⟨p, v, D.point, ((p : ℕ) ^ v.level * y.scale).log, modelAt L p v.level x.scale D'.point, fun _ _ => (levels _).on_model⟩

variable (𝒰) in
def Converges (z : I → Datum L n) (t : Touch L n) : Prop := ∃ (π : Point (FieldUltrapower 𝒰 L) (lin t.E)) (y : Tendsto (z · |>.y) 𝒰 (generic (matrices L) n)) (x : Gen L 𝒰 (z · |>.T)),
  IsLimit (z · |>.v) π ∧ ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), t.y X = π ((gen_of_tendsto y (z · |>.ξ)).emb X) ∧ t.x X = π (x.emb (mirror L n X))

section
variable {F : Type} [VField F] {p : I → Nat.Primes} {𝕜 : ∀ i, Residue (matrices L) (p i)} {s : ∀ i, Spot (matrices L) (p i)} {π : Point (FieldUltrapower 𝒰 L) (lin F)}
  {x : ∀ i, Centre n (𝕜 i)} {J : SitedFieldEmbedding (Const L) (lin F)} (o : π.Over (.ulim 𝒰 fun _ => (constants L).incl) J) (good : Good 𝒰 x)
include o good

omit [NeZero n] in
theorem tendsto_disc (D : ∀ i, Disc (x i) (s i)) (h : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (D · |>.point))) : Tendsto (D · |>.point) 𝒰 (generic (matrices L) n) := by
  have has i j : (𝕜 i).Has ((D i).point.α j) ((x i).red j) := by
    have small : ‖(𝕜 i).num (D i).ε.val‖ < 1 := lt_of_pow_lt_pow_left₀ (D i).ε.order zero_le_one (by
      rw [← norm_pow, ← map_pow, Root.pow_eq, one_pow]; exact Residue.norm_prime_lt)
    refine add_zero ((x i).red j) ▸ has_add ((x i).has j) ?_
    simpa [Residue.Has] using mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) small (show ‖(𝕜 i).num ((D i).u j)‖ ≤ 1 from
      (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl (p i)))).mem_of_integral (((D i).int j).map (𝕜 i).num.toIntAlgHom).tower_top)
  have lim (t : FarTest L n) := (Contact.tendsto_value 𝒰 (fun _ => (constants L).incl) (fun i => modelAt L (p i) (s i).level (x i).scale (D i).point) t).congr
    (f₂ := fun i => FarPoint.count (matrices L) (D i).point t) fun i => FarPoint.sameCounts_scale _ _ _ t
  exact (tendsto_generic_iff _).2 ⟨good.far, .of_forall fun i => ⟨(x i).linear.stable, add_mem (x i).linear.mem (Submodule.smul_mem _ _ (D i).mem)⟩, fun K k => by
      filter_upwards [good.inj k, good.large.eventually (eventually_isLow_of_compact k)] with i inj low a u b v e
      have r {t} m := has_site (𝕜 := 𝕜 i) (x := (D i).point) (α := integerLift (x i).red) (by simpa using has i) (low _ t (x i).integral m)
      exact inj u v (has_unique (r u) (e ▸ r v)), fun t ε z =>
    (((isGeneric_true o good D h t ▸ lim t).sub ((tendsto_leastCount _ t).comp (tendsto_stableRecedingFilter.2 ⟨good.far, .of_forall (x · |>.linear.stable)⟩))).eventually_le_const
      ((sub_self _).trans_lt z)).mono fun _ => sub_le_iff_le_add'.1⟩

theorem emb_disc (D : ∀ i, Disc (x i) (s i)) (h : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (D · |>.point)))
    (k : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (x · |>.1))) (m : legFunctions _ n X) : h.emb X = k.emb X := by
  let D' (i) : Disc (x i) (s i) := ⟨(D i).ε, (D i).deep, 0, zero_mem _, fun _ => isIntegral_zero⟩
  have e : limAt s π (x · |>.scale) (x · |>.1) = limAt s π (x · |>.scale) (D' · |>.point) := by simp [D', Disc.point]
  have k' := e ▸ k
  rw [k.emb_congr _ k' e, (isGeneric_true o good D h).emb_point _ o h, (isGeneric_true o good D' k').emb_point _ o k']
  exact congrArg (π ·) (emb_eq_of_lattice (tendsto_disc o good D h) (tendsto_disc o good D' k') (fun _ => rfl) _ _ m)
end

set_option maxHeartbeats 800000 in
theorem exists_forall_meets_datum {β : Set (GL (Fin n) 𝔸)} (k : IsCompact β) {P : Datum L n → Prop}
    (h : ∀ {I : Type} (𝒰 : Ultrafilter I) z (t : Touch L n), t.label.1 ∈ β → Converges 𝒰 z t → ∃ i, P (z i)) :
    ∃ (d : GenericityCondition L n) (B : ℕ) (C : Finset (Probe L n)), ∀ (p) (𝕜 : Residue (matrices L) p) (y x : Centre n 𝕜) (v), y.Meets d → x.Meets d → Linked y x (β ∩ special n) B →
      (∀ c ∈ C, |c.drift y x v| ≤ 1 / (B + 1)) → ∀ (D : Disc y v) (D' : Disc x v), P (datum D D') := by
  by_contra! no
  choose p 𝕜 y x s my mx linked small D D' bad using fun i : GenericityCondition L n × ℕ × Finset (Probe L n) => no i.1 i.2.1 i.2.2
  choose label mem c link lifts apart scale using (linked · |>.out)
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop ×ˢ atTop : Filter (GenericityCondition L n × ℕ × Finset (Probe L n)))
  have t := tendsto_id.mono_left le
  have : Unbounded (𝒰 : Filter (GenericityCondition L n × ℕ × Finset (Probe L n))) := ⟨_, t.snd.fst⟩
  have gy : Good 𝒰 y := good_of_meets fun d => (t.fst.eventually_ge_atTop d).mono fun i l => l _ _ _ (my i)
  have gx : Good 𝒰 x := good_of_meets fun d => (t.fst.eventually_ge_atTop d).mono fun i l => l _ _ _ (mx i)
  obtain ⟨l, m, lim : Tendsto label 𝒰 _⟩ := (k.inter_right isClosed_special).ultrafilter_le_nhds (𝒰.map label) (le_principal_iff.2 (univ_mem' mem : _ ∈ (𝒰 : Filter _)))
  have lin := FormsAsCovers.Blur.True.special_le m.2; have det := FormsAsCovers.Blur.True.absDet_special _ m.2
  obtain ⟨E, _, π, Λ⟩ := exists_isLimit 𝒰 s
  obtain ⟨J, o, exact⟩ := Λ.exists_const
  replace small (r g θ) : Tendsto (fun i => drift (y i) (x i) (s i) r g θ) 𝒰 (𝓝 0) := (exists_probe_drift_eq r g θ).elim fun c e => squeeze_zero_norm'
    ((t.snd.snd.eventually_ge_atTop {c}).mono fun i l => e (y i) (x i) _ ▸ small i c (singleton_subset_iff.1 l)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp t.snd.fst)
  have act {ι : Type} [Finite ι] (X : Lin.Sub _ ι) := gx.emb_act gy link lifts (fun B => by
      obtain ⟨K, k, swap⟩ := exists_apart_swap n B
      filter_upwards [gx.inj k, (tendsto_natCast_atTop_atTop.comp t.snd.fst).eventually_ge_atTop B] with i inj l
      exact ⟨⟨l.trans (apart i).le, fun z h => (apart i).out z (h.trans l)⟩, swap (link i) (l.trans (apart i).le) inj⟩) scale lin det lim X
  obtain ⟨u, v, -, -, contact⟩ := Λ.isContact o exact gy gx small lin det act D D'
  have same : SameCounts _ (both _ _) J (both (limAt s π (y · |>.scale) (y · |>.1)) (limAt s π (x · |>.scale) (x · |>.1))) := fun t =>
    ((t.eventually_value _ _).and (t.eventually_value _ _)).exists.elim fun g h => h.1.symm.trans ((Λ.counts o t g (small t g)).2.trans h.2)
  have hy : IsGeneric (matrices L) J (limAt s π (y · |>.scale) (y · |>.1)) := fun t => (same (t.relabel .inl fun _ => id)).trans (gy.isGeneric t)
  have hx : IsGeneric (matrices L) J (limAt s π (x · |>.scale) (x · |>.1)) := fun t => (same (t.relabel .inr fun _ => id)).trans (gx.isGeneric t)
  refine (h 𝒰 (fun i => datum (D i) (D' i)) ⟨E, u.emb, v.emb.comp (mirror L n), ⟨l, lin, det⟩, m.2, fun ι _ X fix => ?_, contact⟩ m.1
    ⟨π, tendsto_disc o gy D u, isGeneric_true o gx D' v, Λ, fun X =>
      ⟨(isGeneric_true o gy D u).emb_point _ o u, (isGeneric_true o gx D' v).emb_point _ o v⟩⟩).elim bad
  obtain ⟨g, one, rfl⟩ := m.2
  rw [SitedFieldEmbedding.comp_apply, emb_disc o gy D u hy fix, emb_disc o gx D' v hx (legFunctions_mirror fix), ← emb_eq_of_both gy.isGeneric gx.isGeneric hy hx same (act X),
    Dense.act_special fix one]

end FormsAsCovers.Blur.Thick.Slides
