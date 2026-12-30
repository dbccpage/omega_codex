import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingLimits

noncomputable section
namespace SteinbergForms.Filling.Stokes.FineListLimitData
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo] [F : Fence W]
  {D D' E : Divisor (m + 1)} {X : Region L} {V : ℕ → Finset Rim} {d : ℕ → Leaf.Side → ℝ} {S : ℕ × ℕ → L.Fun} {t : ℝ} (P : FineListLimitData X V d)
open Stage (Blocks mix)
open ValuedField

omit [SteinbergRankThree.Datum] [AdicField σ K] in
theorem len_act_of_onto {a : K.Map Unit Unit} {M N : K.Mod Unit} (_ : N ≲ ball 0) (l : M ≤ N) (w : N ≲ M) (h : M ≤ a.act M) : len (a.act N) (a.act M) = len N M := by
  refine len_act' (disjoint_iff.2 (rk_eq_zero.1 ((rk_nonneg _).antisymm' ?_))) w
  rw [sup_of_le_left l, w.span_le.antisymm (ValuedField.span.mono l)]
  linarith [a.rk_exact (ValuedField.span M), rk_mono ((ValuedField.span.mono h).trans (span_act a M).le)]

def frame (p : D ∈ poles W) : P.pow.K.Mod Unit := (P.lim (P.exists_greatest p).choose).lattice

theorem le_frame (p : D ∈ poles W) (h : P.Within W D 0 S) : (P.lim S).lattice ≤ P.frame p := (P.exists_greatest p).choose_spec.2 S h

theorem frame_le (p : D ∈ poles W) : P.frame p ≤ ball 0 := Bop.deep_iff.1 (deep_lim _ (by simpa using (P.exists_greatest p).choose_spec.1.deep p))

theorem move_frame (p : D ∈ poles W) {g : Equiv.Perm Site} (h : ∀ s ∈ L.sites ∪ X.sites, g s = s) : move g (P.frame p) ≤ P.frame p := by
  have f s k := h s (.inl k)
  refine le_trans (le_of_eq ?_) (P.le_frame p fun q => ((P.exists_greatest p).choose_spec.1 q).mono fun _ => (Good.stable.copy f).2)
  simp [frame, lim, read, Jet.read_copy _ f _ h, ← Finset.smul_sum, limitBoundedOperator_perm]

theorem sup_mem (p : D ∈ poles W) : D ⊔ 0 ∈ poles W := (Finsupp.mem_supported' ..).2 fun l i => by simp [(Finsupp.mem_supported' ..).1 p l i]

theorem mul_lattice_le {M} {a b : X.forms} (p : D ∈ poles W) (w : P.Within W D 0 S) (o : ∀ i, (S i).On X.sitesᶜ) (p' : D' ∈ poles W)
    (le : (Bop.val (P.values b)).act (P.frame p') ≤ M) (h : ∀ q : Request X.A W, ∃ x T, P.Within W D' 0 T ∧ ∀ᶠ i in P.𝒰, Shrinks (x i) q.err ∧ ∀ y ∈ X.Z.O ×ˢ q.set,
      Weak (y.1 • P.view.U i) (blob y.2 (P.view.r i)) q.err (pw q.depth) (L.left (a.1 i.1 y) (times S x i) - L.left (b.1 i.1 y) (T i))) :
    (P.values a * P.lim S).lattice ≤ M := by
  obtain ⟨s, da⟩ := (P.limited_diag a).exists_le
  obtain ⟨t, db⟩ := (P.limited_diag b).exists_le
  have scale (c : X.forms) {D S} (p : D ∈ poles W) (w : P.Within W D 0 S) :
      (limitBoundedOperator P.pow fun i => (Bop.power K (-s)).1 * (P.diag c i * P.read i (S i))).lattice = twist (-s) (P.values c * P.lim S).lattice := by
    have := limited (w.deep p)
    rw [limitBoundedOperator_mul P.pow, limitBoundedOperator_mul P.pow, lim_power, lattice_mul]; exact act_scalarMap ..
  rw [← twist_le_twist_iff (t := -s), ← scale a p w]
  refine lattice_lim_le (t := min (t - s) 0) _ ((w.deep p).mp (da.mono fun _ a b => (Deep.power (-s)).mul (a.mul b le_rfl))) (fun θ ε e => ?_) inf_le_right
  obtain ⟨x, T, v, h⟩ := h (P.interior.ask (θ + s) ε)
  obtain ⟨g, k⟩ := ((h.and (P.eventually_zone W)).mono fun i h => P.read_weak a b (o i) fun j => h.1.2 _ (h.2 j).2).choice
  obtain ⟨U, k⟩ := (k.mono (q := fun i => ∃ U, (∀ C, Stable C → C (T i) → C U) ∧ Small (θ + s) ε (P.diag a i * P.read i (S i) * g i • x i - P.diag b i * P.read i U))
    fun _ ⟨f, h⟩ => ⟨_, fun _ s => (s.copy f).2, h⟩).choice
  have u : P.Within W D' 0 U := fun q => (v q).mp (k.mono fun _ h => h.1 _ Good.stable)
  refine ⟨_, fun i => g i • x i, (scale b p' u).trans_le ((twist _).mono ((lattice_mul ..).trans_le ((act_mono _ (P.le_frame p' u)).trans le))), ?_⟩
  filter_upwards [h, k, db, u.deep p'] with i h k db du
  exact ⟨(Deep.power (-s)).mul (db.mul du le_rfl) (inf_le_left.trans (by linarith)), h.1.perm _, (k.2.mul_left (.power (-s))).of_eq (by noncomm_ring)⟩

theorem act_frame {a : X.forms} (h : X.AnnulusValuationGe a.1 (low ·.2 E)) (e : E ∈ poles W) (p : D ∈ poles W) (p' : D' ∈ poles W) (l : E + D ≤ D') :
    (Bop.val (P.values a)).act (P.frame p) ≤ P.frame p' := by
  refine act_le_iff.2 (P.lattice_le p (fun S w o => act_le_iff.1 ?_) (P.exists_greatest p).choose_spec.1)
  obtain ⟨x, T, thin, ⟨_, _, _, _, sec⟩, obeys, c⟩ := View.Acts.obeys (V := P.view) (φ := (low · E)) (ψ := (low · D)) (P.finer (AnnulusStageData.eventually_acts a.2.1.1 W))
    ((h.walls F.subset).comp P.tendsto) ⟨_, sup_mem p, le_sup_right, 0, fun q => (w q).mono fun _ h => h.widen p (sup_mem p) le_sup_left le_rfl⟩
    (fun Y y => (w (y.ask 0)).mono fun _ h => h.2.weaken fun z i => by rw [y.divisorWeight_eq_powNeg_of_interior p i, sub_zero]) (by simpa using mild_low e 0) (by simpa using mild_low p 0)
  rw [← lattice_mul]
  refine P.mul_lattice_le (b := 1) p w o p' (by simp) fun q => ⟨x, T, fun q => ?_, ((thin _ q.pos).and (c q)).mono fun _ h => by simpa using h⟩
  filter_upwards [sec q, obeys _ q.interior] with i s o
  exact Good.widen (B := 0) ⟨s.1, o.weaken fun z k => by simp [q.interior.divisorWeight_eq_powNeg_of_interior (add_mem e p) k]⟩ (add_mem e p) p' l le_rfl

def part (s : ℕ → Set Rim) (i : ℕ × ℕ) : Bop K := mix (P.block i) fun j => (s i.1).indicator 1 ((P.list i).rim j)

theorem deep_part (s i) : Deep 0 (P.part s i) := (P.blocks i).deep fun _ => by unfold indicator; split; exacts [.one, .zero]
@[fun_prop] theorem limited_part (s) : Limited P.𝒰 (P.part s) := limited (.of_forall (P.deep_part s))

theorem on_indicator (s : Set Rim) (c T) : (s.indicator 1 c : Bop K).On T := by unfold indicator; split <;> simp

theorem part_read (s i S) : P.part s i * P.read i S = ∑ j, {j | (P.list i).rim j ∈ s i.1}.indicator (P.jets i · |>.read S) j := by
  rw [read_eq, part, (P.blocks i).mix_mul_mix fun _ => on_indicator ..]
  exact Finset.sum_congr rfl fun j _ => by by_cases h : (P.list i).rim j ∈ s i.1 <;> simp [h, block_read]

theorem deep_jet {s i j} {S : L.Fun} (h : (P.list i).rim j ∈ s i.1) (k : Deep t (P.part s i * P.read i S)) : Deep t ((P.jets i j).read S) := by
  refine (((P.blocks i).proj j).deep.mul k).of_eq ?_
  rw [read_eq, part, (P.blocks i).mix_mul_mix fun _ => on_indicator .., mix, (P.blocks i).mul_sum]; simp [h, block_read]

theorem commute_part (s a) : Commute (limitBoundedOperator P.pow (P.part s)) (P.values a) := by
  refine (limitBoundedOperator_mul P.pow (P.limited_part s) (P.limited_diag a)).symm.trans (.trans (congrArg _ (funext fun i => ?_)) (limitBoundedOperator_mul _ (P.limited_diag a) (P.limited_part s)))
  rw [part, diag, (P.blocks i).mix_mul_mix fun _ => on_indicator .., (P.blocks i).mix_mul_mix fun _ => Region.on_form ..]
  exact congrArg _ (funext fun _ => (on_indicator _ _ _).commute (Region.on_form ..) disjoint_compl_right)

def Full : Prop := ∃ (N : ℕ) (t : ℝ), ∀ ε > 0, ∃ S, P.Within (coords m) ((N : ℝ) • border m) 0 S ∧ P.total.rank ≤ (P.lim S).count t + ε

theorem lattice_values (full : P.Full) {p} (h : p ∈ X.units ∅) : (P.values p).lattice = ball 0 := by
  obtain ⟨-, int, rfl | inj⟩ := h; · simp
  obtain ⟨N, t, full⟩ := full
  have pole := border_smul_mem (W := coords m) N
  have one := P.deep_values int fun _ _ => le_rfl
  have onto : P.frame pole ≤ (Bop.val (P.values p)).act (P.frame pole) := by
    refine P.lattice_le pole (fun S w o => ?_) (P.exists_greatest pole).choose_spec.1
    simpa using P.mul_lattice_le (a := 1) pole w o pole le_rfl fun q => by
      obtain ⟨x, T, b, -, h⟩ := View.Inj.onto (V := P.view) (N := N) (S := times S fun _ => (Bop.power K N)⁻¹.1) (P.finer inj) (P.finer (AnnulusStageData.eventually_acts p.2.1.1 _))
        (int.comp P.tendsto) (fun q => (w _).mono fun _ h => by simpa using! h.scale (.power_inv N)) (q.add (-N))
      refine ⟨x, times T fun _ => (Bop.power K N).1, fun q => (b _).mono fun _ h => by simpa using! h.scale (.power N), h.mono fun i h => ⟨h.1, fun y m => ?_⟩⟩
      exact ((h.2 y m).smul (.power N)).cast (by simp [times, smul_sub, smul_smul, ← op_mul, mul_assoc, ← (commute_power N (x i)).eq])
  let f := limitBoundedOperator P.pow fun _ => P.total
  have proj : Bop.IsProj f := ⟨deep_lim _ (.of_forall fun _ => P.proj_total.1.deep), by simp only [f, ← limitBoundedOperator_mul P.pow (.const _) (.const _), P.proj_total.1.idem]⟩
  have prod (a : X.forms) : (f * P.values a).len 1 = P.total.rank * (P.values a).len 1 := by
    obtain ⟨R, l, u, v⟩ := P.apart
    refine tendsto_nhds_unique ((limitBoundedOperator_mul P.pow (.const P.total) (P.limited_diag a) ▸ tendsto_len_limitBoundedOperator P.pow 1).congr fun i => ?_)
      ((tendsto_len_limitBoundedOperator P.pow 1 (P.limited_diag a)).const_mul _)
    exact P.proj_total.1.len_mul u (.sum fun j _ => (v i j).mul ((a.2.1.2 ..).mono (compl_subset_compl.2 l))) disjoint_compl_right 1
  have comm : f * P.values p = P.values p * f := (limitBoundedOperator_mul P.pow (.const _) (P.limited_diag p)).symm.trans (.trans (congrArg _ (funext fun i =>
    Commute.sum_right _ _ _ fun j _ => (P.commute_total i j).mul_right (P.proj_total.2.1.commute (Region.on_form ..) disjoint_compl_right))) (limitBoundedOperator_mul _ (P.limited_diag p)))
  have rank : f.rank = P.total.rank := by simpa [proj.len, Bop.IsProj.one.len] using prod 1
  have top : P.frame pole ≤ f.lattice := by
    refine Bop.lattice_le_iff.2 ⟨_, deep_zero_iff.1 (Bop.deep_iff.2 (P.frame_le pole)), ?_⟩
    rw [lim, ← limitBoundedOperator_mul P.pow (.const _) (limited ((P.exists_greatest pole).choose_spec.1.deep pole))]
    simp only [read, LinearMap.sum_apply, Finset.mul_sum]
    exact congrArg _ (funext fun i => Finset.sum_congr rfl fun j _ => by rw [← P.block_read, ← mul_assoc, P.commute_total, (P.jets i j).mul_read, block_read])
  have bot : f.lattice ≤ twist (-t) (P.frame pole) := by
    rw [proj.lattice] at top ⊢
    have le := top.trans (lat_le_sub _)
    refine lat_le_of_fib (by simpa using (twist (-t)).mono le) (eq_of_le_of_rk_le (by rw [fib_twist]; exact (lead_mono le_rfl le).trans (lead_sub ..).le) (le_of_forall_pos_le_add fun ε e => ?_)).ge
    obtain ⟨S, w, l⟩ := full ε e
    exact ((red.rk_eq _).trans rank).trans_le (l.trans (add_le_add_left (rk_mono (lead_mono le_rfl (P.le_frame pole w))) _))
  have b := f.lattice_within_ball 0
  have w : f.lattice ≲ P.frame pole := within_twist_iff.1 bot.within
  have eq := len_eq_of_le_right f.lattice (act_mono (Bop.val (P.values p)) top) (w.trans_le onto)
  rw [inf_of_le_right (by rw [← lattice_mul, ← comm]; exact Bop.lattice_mul_le _ (deep_zero_iff.1 one))] at eq
  have le : f.lattice ≤ (f * P.values p).lattice := by
    rw [comm, lattice_mul]
    exact le_of_len (w.trans_le (onto.trans (act_mono _ top))) (by linarith [len_mono_right f.lattice onto w, len_act_of_onto b top w onto])
  have := Bop.len_le_of_lattice le 1
  rw [prod, proj.len zero_le_one, rank, one_mul, le_mul_iff_one_le_right P.proj_total.2.2] at this
  exact (Bop.deep_iff.1 one).antisymm (nakayama (Y := ball 0) (t := 1) (by simpa using le_of_len (by within) ((one.colen zero_le_one).trans_le (sub_nonpos.2 this))) one_pos)

theorem exists_value (full : P.Full) : ∃ v : X.B →+* Bop P.pow.K, ∀ a, v (X.incl a) = P.values a :=
  Region.exists_lift _ (fun a h => (limitBoundedOperator_eq_zero_iff _ (P.limited_diag a)).2 fun s =>
    (P.deep_values (h fun _ => s) fun _ _ => le_rfl).len ▸ tendsto_len_limitBoundedOperator P.pow s (P.limited_diag a)) fun _ h =>
      let ⟨_, _, e⟩ := Bop.lattice_le_iff.1 (show (1 : Bop _).lattice ≤ _ from (P.lattice_values full h).ge.trans_eq' (by simp)); .of_mul_eq_one _ e.symm

end SteinbergForms.Filling.Stokes.FineListLimitData
