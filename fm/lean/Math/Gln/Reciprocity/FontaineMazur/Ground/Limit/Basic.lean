import Gln.Reciprocity.FontaineMazur.Ground.Limit.Depth

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales.BundleLimit

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} (A : c.BundleLimit D E E')

def HasLim (S : ∀ i, (E i).Sub) : Prop := ∃ S', A.SubLim S S'

def limSub (S : ∀ i, (E i).Sub) : E'.Sub := Classical.epsilon (A.SubLim S)

def limLat (Y : ∀ i, (E i).Lat) : E'.Lat :=
  @Classical.epsilon _ ⟨E'.o⟩ (A.LatLim Y)

variable {A} {S T : ∀ i, (E i).Sub} {S' T' : E'.Sub} {Y Z : ∀ i, (E i).Lat}
  {Y' Z' : E'.Lat} {δ : ∀ i, Λ i} {δ' : Λ'} {a : ℝ}

theorem HasLim.subLim (h : A.HasLim S) : A.SubLim S (A.limSub S) := Classical.epsilon_spec h

theorem SubLim.hasLim (h : A.SubLim S S') : A.HasLim S := ⟨S', h⟩

theorem HasLim.of_degGE (h : ∀ᶠ i in c.filter, (S i).DegGE (a * c.factor i)) : A.HasLim S :=
  (A.exists_of_degGE h).imp fun _ h => h.1

theorem HasLim.of_approx
    (h : ∀ ε > (0 : ℝ), ∃ T, A.HasLim T ∧ ∀ᶠ i in c.filter, dist (S i) (T i) ≤ ε) : A.HasLim S :=
  A.exists_of_approx fun ε pos =>
    have ⟨T, ⟨T', lim⟩, near⟩ := h ε pos; ⟨T, T', lim, near⟩

theorem HasLim.of_approx_degGE (h : ∀ ε > (0 : ℝ), ∃ a : ℝ, ∀ᶠ i in c.filter,
    ∃ T : (E i).Sub, T.DegGE (a * c.factor i) ∧ dist (S i) T ≤ ε) : A.HasLim S :=
  .of_approx fun ε pos => by
    obtain ⟨a, h⟩ := h ε pos
    obtain ⟨T, h⟩ := skolem.1 h
    exact ⟨T, .of_degGE (h.mono fun _ h => h.1), h.mono fun _ h => h.2⟩

namespace SubLim

protected theorem bot : A.SubLim (fun i => (⊥ : (E i).Sub)) ⊥ := A.bot

protected theorem top : A.SubLim (fun i => (⊤ : (E i).Sub)) ⊤ := A.top

protected theorem sup (h : A.SubLim S S') (k : A.SubLim T T') :
    A.SubLim (fun i => S i ⊔ T i) (S' ⊔ T') := A.sup h k

protected theorem inf (h : A.SubLim S S') (k : A.SubLim T T') :
    A.SubLim (fun i => S i ⊓ T i) (S' ⊓ T') := A.inf h k

section Finite

variable {κ : Type*} {S : κ → ∀ i, (E i).Sub} {S' : κ → E'.Sub}

theorem finset_sup (s : Finset κ) (h : ∀ k ∈ s, A.SubLim (S k) (S' k)) :
    A.SubLim (fun i => s.sup fun k => S k i) (s.sup S') := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sup_cons] using h.1.sup (ih h.2)

theorem finset_inf (s : Finset κ) (h : ∀ k ∈ s, A.SubLim (S k) (S' k)) :
    A.SubLim (fun i => s.inf fun k => S k i) (s.inf S') := by
  induction s using Finset.cons_induction with
  | empty => exact .top
  | cons k s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.inf_cons] using h.1.inf (ih h.2)

protected theorem iSup [Finite κ] (h : ∀ k, A.SubLim (S k) (S' k)) :
    A.SubLim (fun i => ⨆ k, S k i) (⨆ k, S' k) := by
  have := Fintype.ofFinite κ
  simpa only [Finset.sup_univ_eq_iSup] using finset_sup .univ fun k _ => h k

protected theorem iInf [Finite κ] (h : ∀ k, A.SubLim (S k) (S' k)) :
    A.SubLim (fun i => ⨅ k, S k i) (⨅ k, S' k) := by
  have := Fintype.ofFinite κ
  simpa only [Finset.inf_univ_eq_iInf] using finset_inf .univ fun k _ => h k

end Finite

theorem tendsto_val (h : A.SubLim S S') : Tendsto (fun i => val (S i)) c.filter (𝓝 (val S')) :=
  A.tendsto_val h

theorem tendsto_relVal (h : A.SubLim S S') (k : A.SubLim T T') :
    Tendsto (fun i => relVal (S i) (T i)) c.filter (𝓝 (relVal S' T')) :=
  h.tendsto_val.sub (h.inf k).tendsto_val

theorem tendsto_dist (h : A.SubLim S S') (k : A.SubLim T T') :
    Tendsto (fun i => dist (S i) (T i)) c.filter (𝓝 (dist S' T')) := by
  simpa only [dist_eq_relVal_add_relVal] using (h.tendsto_relVal k).add (k.tendsto_relVal h)

theorem val_eq_of_tendsto (h : A.SubLim S S') (k : Tendsto (fun i => val (S i)) c.filter (𝓝 a)) :
    val S' = a := tendsto_nhds_unique h.tendsto_val k

theorem val_eq (h : A.SubLim S S') (eq : ∀ᶠ i in c.filter, val (S i) = a) : val S' = a :=
  h.val_eq_of_tendsto (tendsto_nhds_of_eventually_eq eq)

theorem val_le (h : A.SubLim S S') (le : ∀ᶠ i in c.filter, val (S i) ≤ a) : val S' ≤ a :=
  le_of_tendsto h.tendsto_val le

theorem le_val (h : A.SubLim S S') (le : ∀ᶠ i in c.filter, a ≤ val (S i)) : a ≤ val S' :=
  ge_of_tendsto h.tendsto_val le

theorem relVal_le (h : A.SubLim S S') (k : A.SubLim T T')
    (le : ∀ᶠ i in c.filter, relVal (S i) (T i) ≤ a) : relVal S' T' ≤ a :=
  le_of_tendsto (h.tendsto_relVal k) le

theorem dist_le (h : A.SubLim S S') (k : A.SubLim T T')
    (le : ∀ᶠ i in c.filter, dist (S i) (T i) ≤ a) : dist S' T' ≤ a :=
  le_of_tendsto (h.tendsto_dist k) le

theorem le_iff (h : A.SubLim S S') (k : A.SubLim T T') :
    S' ≤ T' ↔ Tendsto (fun i => relVal (S i) (T i)) c.filter (𝓝 0) :=
  relVal_eq_zero_iff.symm.trans
    ⟨fun eq => eq ▸ h.tendsto_relVal k, tendsto_nhds_unique (h.tendsto_relVal k)⟩

theorem eq_iff (h : A.SubLim S S') (k : A.SubLim T T') :
    S' = T' ↔ Tendsto (fun i => dist (S i) (T i)) c.filter (𝓝 0) :=
  dist_eq_zero.symm.trans ⟨fun eq => eq ▸ h.tendsto_dist k, tendsto_nhds_unique (h.tendsto_dist k)⟩

protected theorem le (h : A.SubLim S S') (k : A.SubLim T T') (le : ∀ᶠ i in c.filter, S i ≤ T i) :
    S' ≤ T' := relVal_nonpos_iff.1 (h.relVal_le k (le.mono fun _ => relVal_nonpos_iff.2))

protected theorem eq (h : A.SubLim S S') (k : A.SubLim T T') (eq : ∀ᶠ i in c.filter, S i = T i) :
    S' = T' := (h.le k (eq.mono fun _ => Eq.le)).antisymm (k.le h (eq.mono fun _ => Eq.ge))

theorem unique (h : A.SubLim S S') (k : A.SubLim S T') : S' = T' := h.eq k (.of_forall fun _ => rfl)

theorem limSub_eq (h : A.SubLim S S') : A.limSub S = S' := h.hasLim.subLim.unique h

theorem of_approx (h : ∀ ε > (0 : ℝ), ∃ T T', A.SubLim T T' ∧ dist S' T' ≤ ε ∧
    ∀ᶠ i in c.filter, dist (S i) (T i) ≤ ε) : A.SubLim S S' := by
  obtain ⟨U, lim⟩ : A.HasLim S := .of_approx fun ε pos =>
    have ⟨T, T', lim, _, near⟩ := h ε pos; ⟨T, lim.hasLim, near⟩
  suffices U = S' from this ▸ lim
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨T, T', k, le, near⟩ := h _ (half_pos pos)
  linarith [lim.dist_le k near, dist_triangle_right U S' T']

theorem of_near (h : A.SubLim S S') (near : Tendsto (fun i => dist (S i) (T i)) c.filter (𝓝 0)) :
    A.SubLim T S' := of_approx fun ε pos =>
  ⟨S, S', h, by simpa using pos.le, by simpa only [dist_comm] using near.eventually_le_const pos⟩

protected theorem congr (h : A.SubLim S S') (eq : ∀ᶠ i in c.filter, S i = T i) : A.SubLim T S' :=
  h.of_near (tendsto_nhds_of_eventually_eq (eq.mono fun _ => dist_eq_zero.2))

theorem degGE (h : A.SubLim S S') (le : ∀ᶠ i in c.filter, (S i).DegGE (a * c.factor i)) :
    S'.DegGE a := by
  obtain ⟨T', k, le⟩ := A.exists_of_degGE le
  exact h.unique k ▸ le

theorem degGE_of_forall_lt (h : A.SubLim S S')
    (le : ∀ b < a, ∀ᶠ i in c.filter, (S i).DegGE (b * c.factor i)) : S'.DegGE a :=
  ⟨(h.degGE (le _ (sub_one_lt a))).finDeg,
    le_of_forall_lt_imp_le_of_dense fun b lt => (h.degGE (le b lt)).le⟩

theorem degGE_of_tendsto (h : A.SubLim S S') {b : ι → ℝ} (le : ∀ᶠ i in c.filter, (S i).DegGE (b i))
    (hb : Tendsto (fun i => b i / c.factor i) c.filter (𝓝 a)) : S'.DegGE a :=
  h.degGE_of_forall_lt fun _ lt => by
    filter_upwards [le, eventually_ge_of_tendsto_div hb lt] with i h₁ h₂
    exact ⟨h₁.finDeg, h₂.trans h₁.le⟩

theorem exists_degGE_near (h : A.SubLim S S') {ε : ℝ}
    (near : ∀ᶠ i in c.filter, ∃ T : (E i).Sub, T.DegGE (a * c.factor i) ∧ dist (S i) T ≤ ε) :
    ∃ T' : E'.Sub, T'.DegGE a ∧ dist S' T' ≤ ε := by
  obtain ⟨T, near⟩ := skolem.1 near
  have le := near.mono fun _ h => h.1
  have k := (HasLim.of_degGE (A := A) le).subLim
  exact ⟨_, k.degGE le, h.dist_le k (near.mono fun _ h => h.2)⟩

theorem degGE_of_approx (h : A.SubLim S S') (near : ∀ ε > (0 : ℝ), ∀ᶠ i in c.filter,
    ∃ T : (E i).Sub, T.DegGE ((a - ε) * c.factor i) ∧ dist (S i) T ≤ ε) : S'.DegGE a := by
  have key (b) (lt : b < a) : S'.DegGE b := by
    refine (E'.isClosed_degGE b).closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
    obtain ⟨T', le, near⟩ := h.exists_degGE_near (near _ (lt_min (half_pos pos) (sub_pos.2 lt)))
    exact ⟨T', ⟨le.finDeg, by linarith [le.le, min_le_right (ε / 2) (a - b)]⟩,
      by linarith [min_le_left (ε / 2) (a - b)]⟩
  exact ⟨(key _ (sub_one_lt a)).finDeg, le_of_forall_lt_imp_le_of_dense fun b lt => (key b lt).le⟩

end SubLim

protected theorem HasLim.sup (h : A.HasLim S) (k : A.HasLim T) : A.HasLim fun i => S i ⊔ T i :=
  (h.subLim.sup k.subLim).hasLim

protected theorem HasLim.inf (h : A.HasLim S) (k : A.HasLim T) : A.HasLim fun i => S i ⊓ T i :=
  (h.subLim.inf k.subLim).hasLim

theorem limSub_sup (h : A.HasLim S) (k : A.HasLim T) :
    A.limSub (fun i => S i ⊔ T i) = A.limSub S ⊔ A.limSub T := (h.subLim.sup k.subLim).limSub_eq

theorem limSub_inf (h : A.HasLim S) (k : A.HasLim T) :
    A.limSub (fun i => S i ⊓ T i) = A.limSub S ⊓ A.limSub T := (h.subLim.inf k.subLim).limSub_eq

@[simp] theorem limSub_bot : A.limSub (fun i => (⊥ : (E i).Sub)) = ⊥ := SubLim.bot.limSub_eq

@[simp] theorem limSub_top : A.limSub (fun i => (⊤ : (E i).Sub)) = ⊤ := SubLim.top.limSub_eq

variable (A) in
include A in
theorem tendsto_dim : Tendsto (fun i => (E i).dim) c.filter (𝓝 E'.dim) :=
  A.top.tendsto_val

variable (A) in
include A in
theorem dim_eq (h : ∀ᶠ i in c.filter, (E i).dim = a) : E'.dim = a :=
  A.top.val_eq h

namespace LatLim

protected theorem o : A.LatLim (fun i => (E i).o) E'.o := A.lat_o

protected theorem sup (h : A.LatLim Y Y') (k : A.LatLim Z Z') :
    A.LatLim (fun i => Y i ⊔ Z i) (Y' ⊔ Z') := A.lat_sup h k

protected theorem inf (h : A.LatLim Y Y') (k : A.LatLim Z Z') :
    A.LatLim (fun i => Y i ⊓ Z i) (Y' ⊓ Z') := A.lat_inf h k

protected theorem vadd (h : A.LatLim Y Y') (k : D.Lim δ δ') :
    A.LatLim (fun i => δ i +ᵥ Y i) (δ' +ᵥ Y') := A.lat_vadd k h

theorem finset_sup' {κ : Type*} {Y : κ → ∀ i, (E i).Lat} {Y' : κ → E'.Lat} {s : Finset κ}
    (hs : s.Nonempty) (h : ∀ k ∈ s, A.LatLim (Y k) (Y' k)) :
    A.LatLim (fun i => s.sup' hs fun k => Y k i) (s.sup' hs Y') := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using h
  | cons k s _ hs ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sup'_cons hs] using h.1.sup (ih h.2)

theorem finset_inf' {κ : Type*} {Y : κ → ∀ i, (E i).Lat} {Y' : κ → E'.Lat} {s : Finset κ}
    (hs : s.Nonempty) (h : ∀ k ∈ s, A.LatLim (Y k) (Y' k)) :
    A.LatLim (fun i => s.inf' hs fun k => Y k i) (s.inf' hs Y') := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using h
  | cons k s _ hs ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.inf'_cons hs] using h.1.inf (ih h.2)

theorem tendsto_val (h : A.LatLim Y Y') :
    Tendsto (fun i => val (Y i) / c.factor i) c.filter (𝓝 (val Y')) :=
  A.lat_tendsto_val h

theorem tendsto_relVal (h : A.LatLim Y Y') (k : A.LatLim Z Z') :
    Tendsto (fun i => relVal (Y i) (Z i) / c.factor i) c.filter (𝓝 (relVal Y' Z')) := by
  simpa only [relVal, sub_div] using h.tendsto_val.sub (h.inf k).tendsto_val

theorem tendsto_dist (h : A.LatLim Y Y') (k : A.LatLim Z Z') :
    Tendsto (fun i => dist (Y i) (Z i) / c.factor i) c.filter (𝓝 (dist Y' Z')) := by
  simpa only [dist_eq_relVal_add_relVal, add_div] using (h.tendsto_relVal k).add (k.tendsto_relVal h)

theorem relVal_le (h : A.LatLim Y Y') (k : A.LatLim Z Z')
    (le : ∀ᶠ i in c.filter, relVal (Y i) (Z i) ≤ a * c.factor i) : relVal Y' Z' ≤ a :=
  le_of_tendsto_div (h.tendsto_relVal k) le

theorem dist_le (h : A.LatLim Y Y') (k : A.LatLim Z Z')
    (le : ∀ᶠ i in c.filter, dist (Y i) (Z i) ≤ a * c.factor i) : dist Y' Z' ≤ a :=
  le_of_tendsto_div (h.tendsto_dist k) le

theorem le_iff (h : A.LatLim Y Y') (k : A.LatLim Z Z') :
    Y' ≤ Z' ↔ Tendsto (fun i => relVal (Y i) (Z i) / c.factor i) c.filter (𝓝 0) :=
  relVal_eq_zero_iff.symm.trans
    ⟨fun eq => eq ▸ h.tendsto_relVal k, tendsto_nhds_unique (h.tendsto_relVal k)⟩

theorem eq_iff (h : A.LatLim Y Y') (k : A.LatLim Z Z') :
    Y' = Z' ↔ Tendsto (fun i => dist (Y i) (Z i) / c.factor i) c.filter (𝓝 0) :=
  dist_eq_zero.symm.trans ⟨fun eq => eq ▸ h.tendsto_dist k, tendsto_nhds_unique (h.tendsto_dist k)⟩

protected theorem le (h : A.LatLim Y Y') (k : A.LatLim Z Z') (le : ∀ᶠ i in c.filter, Y i ≤ Z i) :
    Y' ≤ Z' := relVal_nonpos_iff.1 (h.relVal_le k (by simpa only [zero_mul, relVal_nonpos_iff]))

protected theorem eq (h : A.LatLim Y Y') (k : A.LatLim Z Z') (eq : ∀ᶠ i in c.filter, Y i = Z i) :
    Y' = Z' := (h.le k (eq.mono fun _ => Eq.le)).antisymm (k.le h (eq.mono fun _ => Eq.ge))

theorem unique (h : A.LatLim Y Y') (k : A.LatLim Y Z') : Y' = Z' := h.eq k (.of_forall fun _ => rfl)

theorem limLat_eq (h : A.LatLim Y Y') : A.limLat Y = Y' :=
  unique (Classical.epsilon_spec (p := A.LatLim Y) ⟨Y', h⟩) h

theorem of_near (h : A.LatLim Y Y')
    (near : Tendsto (fun i => dist (Y i) (Z i) / c.factor i) c.filter (𝓝 0)) : A.LatLim Z Y' :=
  A.lat_congr h near

protected theorem congr (h : A.LatLim Y Y') (eq : ∀ᶠ i in c.filter, Y i = Z i) : A.LatLim Z Y' :=
  h.of_near (tendsto_nhds_of_eventually_eq (eq.mono fun _ eq => by simp [eq]))

theorem of_boundedBy (k : D.Lim δ δ') (h : ∀ᶠ i in c.filter, (Y i).BoundedBy (δ i)) :
    A.LatLim Y (A.limLat Y) :=
  Classical.epsilon_spec (p := A.LatLim Y) (A.lat_exists_lim k h)

theorem boundedBy (h : A.LatLim Y Y') (k : D.Lim δ δ')
    (le : ∀ᶠ i in c.filter, (Y i).BoundedBy (δ i)) : Y'.BoundedBy δ' :=
  ⟨k.nonneg (le.mono fun _ h => h.nonneg), (A.lat_o.vadd k.neg).le h (le.mono fun _ h => h.ge),
    h.le (A.lat_o.vadd k) (le.mono fun _ h => h.le)⟩

theorem exists_between (h : A.LatLim Y Y') (k : A.LatLim Z Z') {X' : E'.Lat}
    (h₁ : Y' ≤ X') (h₂ : X' ≤ Z') : ∃ X, A.LatLim X X' ∧ ∀ i, Y i ≤ Z i → Y i ≤ X i ∧ X i ≤ Z i := by
  obtain ⟨X, lim⟩ := A.lat_exists_family X'
  have := (lim.sup h).inf k
  rw [sup_eq_left.2 h₁, inf_eq_left.2 h₂] at this
  exact ⟨_, this, fun i le => ⟨le_inf le_sup_right le, inf_le_right⟩⟩

end LatLim

variable (A) in
theorem exists_latLim_boundedBy (h : Y'.BoundedBy δ') (k : D.Lim δ δ') (pos : ∀ i, 0 ≤ δ i) :
    ∃ Y, A.LatLim Y Y' ∧ ∀ i, (Y i).BoundedBy (δ i) := by
  obtain ⟨Y, lim, le⟩ := (A.lat_o.vadd k.neg).exists_between (A.lat_o.vadd k) h.ge h.le
  refine ⟨Y, lim, fun i => ?_⟩
  have := le i (inf_eq_left.1 <| by
    rw [← Bundle.Lat.inf_vadd, inf_eq_left.2 ((neg_nonpos.2 (pos i)).trans (pos i))])
  exact ⟨pos i, this.1, this.2⟩

namespace SubLim

protected theorem cut (h : A.SubLim S S') (hY : A.LatLim Y Y') (hZ : A.LatLim Z Z') :
    A.LatLim (fun i => (S i).cut (Y i) (Z i)) (S'.cut Y' Z') := A.lat_cut h hY hZ

protected theorem red (h : A.SubLim S S') (k : D.Lim δ δ') :
    A.LatLim (fun i => (S i).red (δ i)) (S'.red δ') := h.cut .o (A.lat_o.vadd k.neg)

theorem tendsto_lengthMod (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ') :
    Tendsto (fun i => lengthMod (δ i) (S i) (T i) / c.factor i) c.filter (𝓝 (lengthMod δ' S' T')) :=
  (hS.red k).tendsto_relVal (hT.red k)

theorem tendsto_contact (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ') :
    Tendsto (fun i => contact (δ i) (S i) (T i) / c.factor i) c.filter (𝓝 (contact δ' S' T')) :=
  ((k.tendsto_size.mul (hS.tendsto_relVal hT)).sub (hS.tendsto_lengthMod hT k)).congr fun i => by
    rw [contact]; ring

theorem tendsto_vol (h : A.SubLim S S') (k : A.LatLim Y Y') :
    Tendsto (fun i => (Y i).vol (S i) / c.factor i) c.filter (𝓝 (Y'.vol S')) :=
  (((h.cut k .o).tendsto_val.sub (h.cut .o k).tendsto_val).add k.tendsto_val).congr fun i => by
    rw [Bundle.Lat.vol]; ring

theorem red_le_red (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ')
    (le : ∀ᶠ i in c.filter, (S i).red (δ i) ≤ (T i).red (δ i)) : S'.red δ' ≤ T'.red δ' :=
  (hS.red k).le (hT.red k) le

theorem lengthMod_le (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ')
    (le : ∀ᶠ i in c.filter, lengthMod (δ i) (S i) (T i) ≤ a * c.factor i) : lengthMod δ' S' T' ≤ a :=
  le_of_tendsto_div (hS.tendsto_lengthMod hT k) le

theorem lengthMod_eq_zero (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ')
    (eq : ∀ᶠ i in c.filter, lengthMod (δ i) (S i) (T i) = 0) : lengthMod δ' S' T' = 0 :=
  eq_of_tendsto_div (hS.tendsto_lengthMod hT k) (by simpa only [zero_mul])

theorem contact_le (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ')
    (le : ∀ᶠ i in c.filter, contact (δ i) (S i) (T i) ≤ a * c.factor i) : contact δ' S' T' ≤ a :=
  le_of_tendsto_div (hS.tendsto_contact hT k) le

theorem contact_eq_zero (hS : A.SubLim S S') (hT : A.SubLim T T') (k : D.Lim δ δ')
    (eq : ∀ᶠ i in c.filter, contact (δ i) (S i) (T i) = 0) : contact δ' S' T' = 0 :=
  eq_of_tendsto_div (hS.tendsto_contact hT k) (by simpa only [zero_mul])

end SubLim

end FontaineMazurTheory.Scales.BundleLimit
