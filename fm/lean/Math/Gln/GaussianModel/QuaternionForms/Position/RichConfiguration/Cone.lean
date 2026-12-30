import Gln.GaussianModel.QuaternionForms.Position.RichConfiguration.RichExtension
import Gln.GaussianModel.QuaternionForms.Position.Nahm.CompactSpaces

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open ConfigurationRing (var)
set_option linter.unusedSectionVars false

variable {F D R R' κ : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R']
  {d : Const F →ᵣ R} {d' : Const F →ᵣ R'} {S : Scaling F D} {Δ : Disc S}

namespace Ground
variable (Γ : Ground Δ)

instance : Γ.pt.IsAnchored := (Γ.good Γ.nonempty.some).anchored

def raw (p : Pt R) (m : Γ.ι → Point d) (x : Point d) : ℝ × ((InnerReading D × Bool) × Γ.ι → ℝ) := (lev p x, fun k => read Δ k.1 p x (m k.2))

def rawPointClosure := closure (range fun i => Γ.raw Γ.pt (var F) (var F i))

def Cone : Type := Γ.rawPointClosure

instance : TopologicalSpace Γ.Cone := inferInstanceAs (TopologicalSpace Γ.rawPointClosure)
instance : MeasurableSpace Γ.Cone := inferInstanceAs (MeasurableSpace Γ.rawPointClosure)
instance : BorelSpace Γ.Cone := inferInstanceAs (BorelSpace Γ.rawPointClosure)
instance : T2Space Γ.Cone := inferInstanceAs (T2Space Γ.rawPointClosure)
instance : SecondCountableTopology Γ.Cone := inferInstanceAs (SecondCountableTopology Γ.rawPointClosure)

def member (i : Γ.ι) : Γ.Cone := ⟨_, subset_closure ⟨i, rfl⟩⟩

theorem dense : DenseRange Γ.member := Subtype.dense_iff.2 (closure_mono (range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
theorem continuous_val : Continuous fun a : Γ.Cone => a.1 := continuous_subtype_val

structure Lands (p : Pt R) (m : Γ.ι → Point d) (x : Point d) (a : Γ.Cone) : Prop where
  ext : conf p m = Γ.pt
  good : Good p x
  raw : Γ.raw p m x = a.1

open Classical in
def spot (m : Γ.ι → Point d) (x : Point d) (p : Pt R) : Γ.Cone := if h : Γ.raw p m x ∈ Γ.rawPointClosure then ⟨_, h⟩ else Γ.member Γ.nonempty.some

variable {Γ} {p : Pt R} {p' : Pt R'} {m : Γ.ι → Point d} {m' : Γ.ι → Point d'} {x y : Point d} {x' y' : Point d'} {a b : Γ.Cone} {P : Profile D}

theorem Lands.lev (h : Γ.Lands p m x a) : lev p x = a.1.1 := congr($(h.raw).1)
theorem Lands.read (h : Γ.Lands p m x a) (k i) : read Δ k p x (m i) = a.1.2 (k, i) := congr($(h.raw).2 (k, i))
theorem Lands.spot (h : Γ.Lands p m x a) : Γ.spot m x p = a := (dite_eq_left (h.raw ▸ a.2)).trans (Subtype.ext h.raw)
theorem Lands.unique (h : Γ.Lands p m x a) (k : Γ.Lands p m x b) : a = b := h.spot.symm.trans k.spot

theorem lands_member (e : conf p m = Γ.pt) (i) : Γ.Lands p m (m i) (Γ.member i) := ⟨e, by simpa [← e] using Γ.good i, by simp [member, raw, ← e]⟩

theorem lands_configuration_var_iff (z : κ → Point d) (f : Γ.ι → κ) (j) : Γ.Lands (conf p z) (fun i => var F (f i)) (var F j) a ↔ Γ.Lands p (fun i => z (f i)) (z j) a := by
  constructor <;> exact fun ⟨a, b, c⟩ => ⟨by simpa using a, by simpa using b, by simpa [raw] using c⟩

theorem lands_spot (e : conf p m = Γ.pt) (g : Good p x) : Γ.Lands p m x (Γ.spot m x p) := by
  suffices h : Γ.raw p m x ∈ Γ.rawPointClosure from have : Γ.Lands p m x ⟨_, h⟩ := ⟨e, g, rfl⟩; this.spot ▸ this
  choose i l r using fun t : Finset (InnerReading D × Bool) × ℕ => Γ.near e g t.1 t.2 (1 / (t.2 + 1)) (by positivity)
  have z : Tendsto (fun t : Finset (InnerReading D × Bool) × ℕ => 1 / (t.2 + 1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd
  refine mem_closure_of_tendsto (f := fun t => Γ.raw p m (m (i t))) (b := atTop ×ˢ atTop) (.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun k => ?_))
    (.of_forall fun t => ⟨_, (lands_member e _).raw.symm⟩) <;> refine tendsto_const_nhds.congr_dist (squeeze_zero' (by simp) ?_ z)
  · exact .of_forall fun t => (l t).le
  filter_upwards [(eventually_ge_atTop {k.1}).prod_mk (tendsto_natCast_atTop_atTop.eventually_ge_atTop |lev p (m k.2)|)] with t h
  exact (r t _ (lands_member e _).good h.2 _ (by simpa using h.1)).le

@[fun_prop] theorem measurable_spot (m : Γ.ι → Point d) (x) : Measurable (Γ.spot m x) := by
  classical
  have r : Measurable (Γ.raw · m x) := by unfold raw; fun_prop
  exact (Measurable.dite (s := Γ.rawPointClosure) (β := Γ.rawPointClosure) measurable_id (measurable_const (a := Γ.member Γ.nonempty.some)) isClosed_closure.measurableSet).comp r

theorem isClosed_lands (m : Γ.ι → Point d) (x) : IsClosed {z : Pt R × Γ.Cone | Γ.Lands z.1 m x z.2} := by
  refine isClosed_iff_frequently.2 fun z f => ?_
  have v : Continuous fun z : Pt R × Γ.Cone => z.2.1 := Γ.continuous_val.comp continuous_snd
  have e : conf z.1 m = Γ.pt := tendsto_nhds_unique_of_frequently_eq ((continuous_configuration m).fst'.tendsto z) tendsto_const_nhds (f.mono fun _ => Lands.ext)
  have g : Good z.1 x := (depth_iff.1 (tendsto_nhds_unique_of_frequently_eq (x.continuous_depthAt.fst'.tendsto z)
    ((ENNReal.continuous_ofReal.comp v.fst.rexp).tendsto z) (f.mono fun _ h => depth_iff.2 ⟨Lands.good h, Lands.lev h⟩))).1
  have : ContinuousAt (Γ.raw · m x) z.1 := g.continuousAt.prodMk (continuousAt_pi.2 fun k => continuousAt_read Δ _ g (lands_member e _).good)
  exact ⟨e, g, tendsto_nhds_unique_of_frequently_eq (this.comp continuousAt_fst) (v.tendsto z) (f.mono fun _ => Lands.raw)⟩

theorem isClosed_lands_all (m : Γ.ι → Point d) (x : κ → Point d) : IsClosed {z : (κ → Γ.Cone) × Pt R | ∀ j, Γ.Lands z.2 m (x j) (z.1 j)} := by
  rw [ofPred_forall]; exact isClosed_iInter fun j => (isClosed_lands m (x j)).preimage (f := fun z : (κ → Γ.Cone) × Pt R => (z.2, z.1 j)) (by fun_prop)

theorem isCompact {K : Set ℝ} (k : IsCompact K) : IsCompact {a : Γ.Cone | a.1.1 ∈ K} := by
  choose M b using read_bound Δ
  have c := isCompact_univ_pi fun k : (InnerReading D × Bool) × Γ.ι => isCompact_Icc (a := -M k.1) (b := M k.1)
  have : Γ.rawPointClosure ⊆ Prod.snd ⁻¹' univ.pi fun k => Icc (-M k.1) (M k.1) :=
    closure_minimal (range_subset_iff.2 fun i k _ => abs_le.1 (b _ (Γ.good _) (Γ.good _))) (c.isClosed.preimage continuous_snd)
  exact IsCompact.of_isClosed_subset (X := Γ.Cone) ((isClosed_closure.isClosedEmbedding_subtypeVal (s := Γ.rawPointClosure)).isCompact_preimage (k.prod c))
    (k.isClosed.preimage Γ.continuous_val.fst) fun a m => ⟨m, this a.2⟩

theorem continuousOn_spot (m : Γ.ι → Point d) (x) : ContinuousOn (Γ.spot m x) {p | conf p m = Γ.pt ∧ Good p x} :=
  (IsInducing.subtypeVal (t := Γ.rawPointClosure)).continuousOn_iff.2 <| ContinuousOn.congr (f := (Γ.raw · m x))
    (fun _ h => (h.2.continuousAt.prodMk (continuousAt_pi.2 fun _ => continuousAt_read Δ _ h.2 (lands_member h.1 _).good)).continuousWithinAt)
    fun _ h => (lands_spot h.1 h.2).raw.symm

theorem exists_ext (a : κ → Γ.Cone) : ∃ q : Pt (ConfigurationRing F (Γ.ι ⊕ κ)), ∀ j, Γ.Lands q (fun i => var F (.inl i)) (var F (.inr j)) (a j) := by
  obtain ⟨z, h, rfl⟩ := (DenseRange.piMap fun _ : κ => Γ.dense).induction_on (p := (· ∈ Prod.fst '' _)) a
    (isClosedMap_fst_of_compactSpace _ (isClosed_lands_all (fun i => var F (.inl i : Γ.ι ⊕ κ)) fun j => var F (.inr j))) fun f =>
      ⟨(_, conf Γ.pt (Sum.elim (var F) fun j => var F (f j))), fun j => (lands_configuration_var_iff ..).2 (lands_member (conf_var _) (f j)), rfl⟩
  exact ⟨_, h⟩

theorem Lands.read_eq (f : Γ.Lands p m x a) (g : Γ.Lands p m y b) (f' : Γ.Lands p' m' x' a) (g' : Γ.Lands p' m' y' b) (k) :
    Position.read Δ k p x y = Position.read Δ k p' x' y' := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨j, l, u⟩ := Γ.near g.ext g.good {(k.1, !k.2)} (|a.1.1| + ε) (ε / 4) (by positivity)
  obtain ⟨i, n, v⟩ := Γ.near f'.ext f'.good {k} (|b.1.1| + ε) (ε / 4) (by positivity)
  simp only [Finset.mem_singleton, forall_eq, read_swap] at u v
  have s := lands_member f.ext
  have t := lands_member f'.ext
  rw [g.lev, (s _).lev] at l
  rw [f'.lev, (t _).lev] at n
  have h₁ := abs_lt.1 (u x f.good (by simp [f.lev, e.le]))
  have h₂ := abs_lt.1 (u _ (s i).good (by rw [(s i).lev]; linarith [abs_sub_abs_le_abs_sub (Γ.member i).1.1 a.1.1, abs_sub_comm (Γ.member i).1.1 a.1.1]))
  have h₃ := abs_lt.1 (v y' g'.good (by simp [g'.lev, e.le]))
  have h₄ := abs_lt.1 (v _ (t j).good (by rw [(t j).lev]; linarith [abs_sub_abs_le_abs_sub (Γ.member j).1.1 b.1.1, abs_sub_comm (Γ.member j).1.1 b.1.1]))
  have := (g.read (k.1, !k.2) i).trans (g'.read _ i).symm
  simp only [read_swap] at this
  have := f.read k j; have := f'.read k j; have := (s i).read k j; have := (t i).read k j
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (Γ) in
def green (P : Profile D) (a b : Γ.Cone) : ℝ := gr Δ P (exists_ext ![a, b]).choose (var F (.inr 0)) (var F (.inr 1))

theorem Lands.gr (f : Γ.Lands p m x a) (g : Γ.Lands p m y b) (o : Off P (a.1.1 - b.1.1)) : gr Δ P p x y = Γ.green P a b :=
  have h := (exists_ext ![a, b]).choose_spec
  (read_eq_iff Δ f.good g.good (h 0).good (h 1).good ((h 0).lev.trans f.lev.symm) ((h 1).lev.trans g.lev.symm)).1 (f.read_eq g (h 0) (h 1)) P (f.lev ▸ g.lev ▸ o)

theorem exists_two (a b : Γ.Cone) : ∃ q : Pt (ConfigurationRing F (Γ.ι ⊕ Fin 2)),
    Γ.Lands q (fun i => var F (.inl i)) (var F (.inr 0)) a ∧ Γ.Lands q (fun i => var F (.inl i)) (var F (.inr 1)) b :=
  (exists_ext ![a, b]).imp fun _ h => ⟨h 0, h 1⟩

theorem continuousAt_green (o : Off P (a.1.1 - b.1.1)) : ContinuousAt (uncurry (Γ.green P)) (a, b) := by
  let x (j : Fin 2) := var F (.inr j : Γ.ι ⊕ Fin 2)
  choose p k using exists_two (Γ := Γ)
  have l (j) := isClosed_lands (Γ := Γ) (fun i => var F (.inl i)) (x j)
  have := continuousAt_of_closed (r := fun (z : Γ.Cone × Γ.Cone) q => Γ.Lands q (fun i => var F (Sum.inl i)) (x 0) z.1 ∧ Γ.Lands q (fun i => var F (Sum.inl i)) (x 1) z.2)
    (((l 0).preimage (continuous_snd.prodMk continuous_fst.fst)).inter ((l 1).preimage (continuous_snd.prodMk continuous_fst.snd)))
    (p := fun z => p z.1 z.2) (fun z => k z.1 z.2) (y := (a, b)) (f := fun _ q => gr Δ P q (x 0) (x 1)) fun q h => by
      have := continuousAt_gr (Δ := Δ) (P := P) h.1.good h.2.good (by rwa [h.1.lev, h.2.lev])
      exact ⟨this.tendsto.comp (continuousAt_snd (p := ((a, b), q))), by simp only [h.1.gr h.2 o, x, (k a b).1.gr (k a b).2 o]⟩
  exact this.congr (mem_of_superset (((isOpen_off P).preimage (Γ.continuous_val.fst.fst'.sub Γ.continuous_val.fst.snd')).mem_nhds o)
    fun z o => (k z.1 z.2).1.gr (k z.1 z.2).2 o)

theorem ext_green (l : a.1.1 = b.1.1) (h : ∀ P c, Off P (a.1.1 - c.1.1) → Γ.green P a c = Γ.green P b c) : a = b := by
  obtain ⟨q, f, g⟩ := exists_two a b
  refine Subtype.ext (Prod.ext l (funext fun ⟨k, i⟩ => ?_))
  have m := lands_member f.ext i
  rw [← f.read, ← g.read]
  refine (read_eq_iff Δ f.good m.good g.good m.good (by rw [f.lev, g.lev, l]) rfl).2 (fun P o => ?_) k
  rw [f.lev, m.lev] at o
  rw [f.gr m o, g.gr m (l ▸ o), h P _ o]

theorem green_adj (o : Off P (a.1.1 - b.1.1)) : Γ.green P.adj b a = Γ.green P a b := by
  obtain ⟨q, f, g⟩ := exists_two a b; rw [← f.gr g o, ← g.gr f o.adj, gr_adj]

instance : SMul D Γ.Cone := ⟨fun σ a => Γ.spot (fun i => var F (.inl i)) (S.move σ (var F (.inr ()))) (exists_ext fun _ : Unit => a).choose⟩

theorem Lands.move (f : Γ.Lands p m x a) (σ : D) : Γ.Lands p m (S.move σ x) (σ • a) := by
  have g := (exists_ext fun _ : Unit => a).choose_spec ()
  have u := f.good.move S σ
  have v := g.good.move S σ
  have l := v.2.trans (g.lev ▸ f.lev ▸ u.2.symm)
  refine ⟨f.ext, u.1, .trans ?_ (lands_spot g.ext v.1).raw⟩
  refine Prod.ext l.symm (funext fun ⟨k, i⟩ => ?_)
  have s := lands_member f.ext i
  have t := lands_member g.ext i
  refine (read_eq_iff Δ u.1 s.good v.1 t.good l (t.lev.trans s.lev.symm)).2 (fun P o => ?_) k
  rw [u.2, f.lev, s.lev] at o
  rw [← gr_adj, ← gr_adj (P := P), gr_move_right, gr_move_right, s.gr f o.adj.shift, t.gr g o.adj.shift]

instance : MulAction D Γ.Cone where
  one_smul a := let ⟨_, f, _⟩ := exists_two a a; (f.move 1).unique (by simpa)
  mul_smul σ τ a := let ⟨_, f, _⟩ := exists_two a a; (f.move _).unique (by simpa using (f.move τ).move σ)

instance : ContinuousSMul D Γ.Cone := by
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_⟩
  let m (i : Γ.ι) := var F (.inl i : Γ.ι ⊕ Unit)
  let x := var F (.inr () : Γ.ι ⊕ Unit)
  choose q h using fun a : Γ.Cone => exists_ext fun _ : Unit => a
  refine continuousAt_iff_ultrafilter.2 fun u l => ?_
  have t : Tendsto (fun z : D × Γ.Cone => q z.2) u (𝓝 _) := (u.map fun z : D × Γ.Cone => q z.2).le_nhds_lim
  have k : Γ.Lands _ m x z.2 := (isClosed_lands m x).mem_of_tendsto (t.prodMk_nhds (continuousAt_snd.mono_left l)) (.of_forall fun z => h z.2 ())
  let s (σ : D) : Γ.ι ⊕ Unit → D := Sum.elim 1 fun _ => σ
  have cs : Continuous s := continuous_pi (Sum.rec (fun _ => continuous_const) fun _ => continuous_id)
  have ne {p a} (h : Γ.Lands p m x a) : ∀ i : Γ.ι ⊕ Unit, (var F i).depthAt p ≠ 0 := Sum.rec (fun i => (lands_member h.ext i).good.1) fun _ => h.good.1
  have mv {p a} (h : Γ.Lands p m x a) (σ) : Γ.Lands (conf p fun i => S.move (s σ i) (var F i)) m x (σ • a) := (lands_configuration_var_iff ..).2 (by simpa [s] using h.move σ)
  have := (S.continuousOn_move (var F) (s z.1, _) (ne k)).tendsto.comp (f := fun z : D × Γ.Cone => (s z.1, q z.2))
    (tendsto_nhdsWithin_iff.2 ⟨((cs.fst'.tendsto z).mono_left l).prodMk_nhds t, .of_forall fun z => ne (h z.2 ())⟩)
  rw [← (mv k z.1).spot]
  exact ((continuousOn_spot m x _ ⟨(mv k z.1).1, (mv k z.1).2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨this,
    .of_forall fun z => ⟨(mv (h z.2 ()) z.1).1, (mv (h z.2 ()) z.1).2⟩⟩)).congr fun z => (mv (h z.2 ()) z.1).spot

end Ground
end QuaternionForms.Position
