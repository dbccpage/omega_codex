import Gln.GaussianModel.RationalPoints.SharpPoints.LimitField
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Sections
import Gln.GaussianModel.RationalPoints.Scalars.Maps

noncomputable section
namespace GaussianFoundations.Points.Flat
open Lin.Sub Filter Topology Rules Limit
variable {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z}
  (Λ : Flat c L') (F : Axis c) {X : ℕ → L.Sub ι} {A : L.Sub ι} {Y N : L'.Sub ι} {S : Set Site} {w : ℝ}

theorem to_sections (X : ℕ → L.Sub ι) : Λ.To (fun n => F.Γ (X n)) (Λ.lim fun n => F.Γ (X n)) :=
  Λ.to_lim_of_neutral fun _ => c.C.neutral (F.const_Γ _)

theorem exists_largest (Y : L'.Sub ι) : ∃ N, (∃ X, Λ.To X Y ∧ Λ.To (fun n => F.Γ (X n)) N) ∧
    ∀ {X Y' N'}, Λ.To X Y' → Y' ≤ Y → Λ.To (fun n => F.Γ (X n)) N' → N' ≤ N := by
  obtain ⟨A, a⟩ := Λ.exists_to Y
  obtain ⟨s, h⟩ := Real.exists_isLUB (s := (fun X : ℕ → L.Sub ι => rk (Λ.lim fun n => F.Γ (X n))) '' {X | Λ.To X Y}) ⟨_, A, a, rfl⟩
    ⟨Nat.card ι, Set.forall_mem_image.2 fun _ _ => rk_le_card _⟩
  obtain ⟨X, e, -, t, k⟩ := Λ.diagonal (q := fun _ (_ : L.Sub ι) => True) (p := fun ε n X => dist X (A n) ≤ ε ∧ s - ε ≤ rk (F.Γ X))
    (fun _ => ⟨⊥, trivial⟩) fun ε p => by
      obtain ⟨_, ⟨X, t, rfl⟩, l, -⟩ := h.exists_between_sub_self p
      filter_upwards [(To.dist_zero t a).eventually_le_const p, (Λ.to_sections F X).tendsto_rk.eventually_const_le l] with n p q using ⟨_, trivial, p, q⟩
  have x := a.congr_dist (squeeze_zero' (by simp) (k.mono fun _ h => h.1) t)
  have g := Λ.to_sections F X
  refine ⟨_, ⟨X, x, g⟩, fun {X' Y' N'} x' l g' => ?_⟩
  have y := Λ.to_sections F fun n => X n ⊔ X' n
  refine (g'.le y fun _ => F.Γ.mono le_sup_right).trans (eq_of_le_of_rk_le (g.le y fun _ => F.Γ.mono le_sup_left) ?_).ge
  exact (h.1 ⟨_, sup_eq_left.2 l ▸ x.sup x', rfl⟩).trans (by simpa using le_of_tendsto_of_tendsto (t.const_sub s) g.tendsto_rk (k.mono fun _ h => h.2))

theorem exists_lax : ∃ Γ : Lax L' L', ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι), (∃ X, Λ.To X Y ∧ Λ.To (fun n => F.Γ (X n)) (Γ Y)) ∧
    ∀ {X N}, Λ.To X Y → Λ.To (fun n => F.Γ (X n)) N → N ≤ Γ Y := by
  choose Γ e m using fun (ι : Type) [Finite ι] => Λ.exists_largest F (ι := ι)
  refine ⟨⟨fun Y => Γ _ Y, top_unique (m _ _ Λ.to_top le_rfl (by simpa using Λ.to_top)), fun {ι} _ => ?_, fun {ι κ _ _ f Y Y'} l => ?_⟩,
    fun Y => ⟨e _ Y, fun t => m _ _ t le_rfl⟩⟩
  · obtain ⟨X, t, g⟩ := e ι ⊥
    refine rk_eq_zero.1 (le_antisymm ((le_of_tendsto_of_tendsto' g.tendsto_rk t.tendsto_rk fun n => ?_).trans_eq rk_bot) (rk_nonneg _))
    obtain ⟨B, o, b, l, e⟩ := F.exists_Γ (X n)
    exact (le_of_mul_le_mul_left (e ▸ (F.rk_sec o b).trans_le (h0_bot_le b F.width_pos.le)) F.width_pos).trans (rk_mono l)
  · obtain ⟨X, t, g⟩ := e ι Y
    have s := Λ.to_sections F fun n => (X n).map f
    exact map_le_iff.1 (((g.map f).le s fun _ => F.Γ.map_le ..).trans (m _ _ (t.map f) (map_le_iff.2 l) s))

def Γ : Lax L' L' := (Λ.exists_lax F).choose

theorem exists_Γ (Y : L'.Sub ι) : ∃ X, Λ.To X Y ∧ Λ.To (fun n => F.Γ (X n)) (Λ.Γ F Y) := ((Λ.exists_lax F).choose_spec Y).1

theorem le_Γ (t : Λ.To X Y) (s : Λ.To (fun n => F.Γ (X n)) N) : N ≤ Λ.Γ F Y := ((Λ.exists_lax F).choose_spec Y).2 t s

theorem const_Γ (Y : L'.Sub ι) : Λ.C (Λ.Γ F Y) := let ⟨_, _, g⟩ := Λ.exists_Γ F Y; ⟨_, g, fun _ => F.const_Γ _⟩

theorem rk_Γ_le (Y : L'.Sub ι) : F.width * rk (Λ.Γ F Y) ≤ h0 ⊥ Y F.width := by
  obtain ⟨X, t, g⟩ := Λ.exists_Γ F Y
  refine le_of_forall_gt_imp_ge_of_dense fun a l => le_of_tendsto (g.tendsto_rk.const_mul _) ((t.eventually_h0_lt l).mono fun n h => ?_)
  obtain ⟨B, o, b, l, e⟩ := F.exists_Γ (X n)
  rw [e, F.rk_sec o b]; exact (h0_bot_mono l le_rfl).trans h.le

theorem to_Γ (t : Λ.To X Y) (o : ∀ n, F.Off (X n)) (h : Tendsto (fun n => h0 ⊥ (X n) F.width) (hyperfilter ℕ) (𝓝 (h0 ⊥ Y F.width))) :
    Λ.To (fun n => F.Γ (X n)) (Λ.Γ F Y) := by
  have s := Λ.to_sections F X
  rwa [← eq_of_le_of_rk_le (Λ.le_Γ F t s) (le_of_mul_le_mul_left ((Λ.rk_Γ_le F Y).trans_eq
    (tendsto_nhds_unique h (by simpa [F.rk_Γ (o _)] using s.tendsto_rk.const_mul F.width))) F.width_pos)]

variable {Λ} in
theorem Optimal.to_Γ (h : Λ.Optimal X Y) (o : ∀ n, On F.sitesᶜ (X n)) : Λ.To (fun n => F.Γ (X n)) (Λ.Γ F Y) :=
  Λ.to_Γ F h.lim (fun n => ⟨h.alg n, o n⟩) (h.tendsto_h0 _)

def Off : Class L' := Λ.K ⊓ (Bdl ⊓ On F.sitesᶜ)

theorem exists_optimal_Γ (h : Λ.Off F Y) : ∃ X, Λ.Optimal X Y ∧ (∀ n, F.Off (X n)) ∧ Λ.To (fun n => F.Γ (X n)) (Λ.Γ F Y) :=
  let ⟨X, p, o⟩ := Λ.exists_optimal_off h.1 h.2.1 F.countable h.2.2; ⟨X, p, fun n => ⟨p.alg n, o n⟩, p.to_Γ F o⟩

theorem rk_Γ_T (h : Λ.Off F Y) (l : w ≤ F.width) : F.width * rk (Λ.Γ F Y ⊓ (Λ.emb (F.T w)).pow ι) = h0 ⊥ Y w :=
  let ⟨_, p, o, g⟩ := Λ.exists_optimal_Γ F h
  tendsto_nhds_unique ((g.inf ((Λ.to_emb _).pow ι)).tendsto_rk.const_mul _) (by simpa only [F.rk_Γ_T (o _) l] using p.tendsto_h0 w)

theorem rk_Γ (h : Λ.Off F Y) : F.width * rk (Λ.Γ F Y) = h0 ⊥ Y F.width := by simpa using Λ.rk_Γ_T F h le_rfl

theorem Γ_emb (h : F.Off A) : Λ.Γ F (Λ.emb A) = Λ.emb (F.Γ A) := by
  obtain ⟨X, t, g⟩ := Λ.exists_Γ F (Λ.emb A)
  refine le_antisymm ((g.le_iff (Λ.to_emb _)).2 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)) (Λ.le_Γ F (Λ.to_emb A) (Λ.to_emb _))
  obtain ⟨δ, d, k⟩ := F.exc_sections_upper_semicontinuous h p
  filter_upwards [((t.le_iff (Λ.to_emb A)).1 le_rfl).eventually_le_const d] with n l
  obtain ⟨B, o, b, le, e⟩ := F.exists_Γ (X n)
  simpa [e, abs_of_nonneg, ← F.Γ_eq_sec o b le_rfl rfl] using k B o ((excess_mono₃ le le_rfl).trans l)

@[simp] theorem Γ_comap (f : Mat κ ι) (Y : L'.Sub ι) : Λ.Γ F (Y.comap f) = (Λ.Γ F Y).comap f :=
  let ⟨_, t, g⟩ := Λ.exists_Γ F Y; (Lax.comap_le ..).antisymm (Λ.le_Γ F (t.comap f) (by simpa using g.comap f))

@[simp] theorem Γ_inf (Y Y' : L'.Sub ι) : Λ.Γ F (Y ⊓ Y') = Λ.Γ F Y ⊓ Λ.Γ F Y' :=
  let ⟨_, t, g⟩ := Λ.exists_Γ F Y; let ⟨_, t', g'⟩ := Λ.exists_Γ F Y'; (Lax.inf_le ..).antisymm (Λ.le_Γ F (t.inf t') (by simpa using g.inf g'))

@[simp] theorem Γ_finsetInf {β : Type*} (s : Finset β) (Y : β → L'.Sub ι) : Λ.Γ F (s.inf Y) = s.inf fun i => Λ.Γ F (Y i) := by
  induction s using Finset.cons_induction <;> simp [*]

@[simp] theorem Γ_inter (Y : κ → L'.Sub ι) : Λ.Γ F (inter Y) = inter fun i => Λ.Γ F (Y i) := Λ.Γ_finsetInf F ..

theorem Γ_const (h : Λ.C Y) (o : On F.sitesᶜ Y) : Λ.Γ F Y = Y :=
  let ⟨_, t, k⟩ := Λ.exists_const_off h F.countable o
  ((Λ.optimal_const t fun n => (k n).1).to_Γ F fun n => (k n).2).unique (t.congr (.of_forall fun n => (F.Γ_const (k n).1 (k n).2).symm))

theorem Γ_conj (G : Axis c) {g} (e : ∀ A : L.Sub ι, G.Γ (perm g A) = perm g (F.Γ A)) (Y : L'.Sub ι) : Λ.Γ G (perm g Y) = perm g (Λ.Γ F Y) := by
  obtain ⟨X, t, s⟩ := Λ.exists_Γ F Y; obtain ⟨X', t', s'⟩ := Λ.exists_Γ G (perm g Y)
  have e' (A : L.Sub ι) : F.Γ (perm g⁻¹ A) = perm g⁻¹ (G.Γ A) := (perm g).eq_iff.1 (by simp [← e])
  refine le_antisymm ((perm g⁻¹).le_iff.1 ?_) (Λ.le_Γ G (Λ.to_perm g t) (by simpa only [e] using Λ.to_perm g s))
  simpa using Λ.le_Γ F (Λ.to_perm g⁻¹ t') (by simpa only [e'] using Λ.to_perm g⁻¹ s')

@[simp] theorem copy_Γ (g) (Y : L'.Sub ι) : Λ.Γ (F.copy g) (perm g Y) = perm g (Λ.Γ F Y) := Λ.Γ_conj F _ (by simp) Y

theorem perm_Γ {g : Equiv.Perm Site} (h : ∀ s ∈ F.sites, g s = s) (Y : L'.Sub ι) : perm g (Λ.Γ F Y) = Λ.Γ F (perm g Y) :=
  (Λ.Γ_conj F F (fun A => (F.perm_Γ h A).symm) Y).symm

theorem on_Γ (l : F.sites ⊆ S) : On S Y → On S (Λ.Γ F Y) := fun ⟨_, k, t, h⟩ =>
  ⟨_, Set.union_subset l k, F.countable.union t, fun g e => by rw [Λ.perm_Γ F fun s m => e s (.inl m), h g fun s m => e s (.inr m)]⟩

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k] [Module k L'.M] [Scalars k L'] [Λ.emb.KeepsScalars k]

instance : Λ.C.HasScalars k := ⟨fun a => by simpa using Λ.C_emb (c.C.toClass.scalar a)⟩
instance : Λ.K.HasScalars k := .mono inferInstance Λ.C_le_K
instance : (Λ.Off F).HasScalars k := by unfold Off; infer_instance
instance (z) : (Λ.tr z).KeepsScalars k := PHom.keepsScalars_of_fixed _ Λ.C Λ.C_le_K fun _ => Λ.tr_const z

@[simp] theorem Sections_scalarComap (f : Matrix ι κ k) (Y : L'.Sub ι) : Λ.Γ F (Y.scalarComap f) = (Λ.Γ F Y).scalarComap f := by
  have e : Λ.To (fun _ => entries L f) (entries L' f) := by simpa [entries] using Λ.to_emb (entries L f)
  have c {X Y} (t : Λ.To X Y) : Λ.To (fun n => (X n).scalarComap f) (Y.scalarComap f) := by simpa only [scalarComap_eq_entries] using (e.inf (t.comap _)).map _
  have m {X Y} (t : Λ.To X Y) : Λ.To (fun n => (X n).scalarMap₂ f) (Y.scalarMap₂ f) := by simpa only [scalarMap_eq_map_entries] using (e.inf (t.comap _)).map _
  obtain ⟨X, t, g⟩ := Λ.exists_Γ F Y; obtain ⟨X', t', g'⟩ := Λ.exists_Γ F (Y.scalarComap f)
  have s := Λ.to_sections F fun n => (X' n).scalarMap₂ f
  exact le_antisymm (scalarMap_le_iff_le_scalarComap.1 (((m g').le s fun _ => F.Γ.scalarMap_map_le ..).trans ((Λ.le_Γ F (m t') s).trans (Lax.mono _ (scalarMap_le_iff_le_scalarComap.2 le_rfl)))))
    (Λ.le_Γ F (c t) (by simpa using c g))

instance : (Λ.Γ F).KeepsScalars k := ⟨fun l => (Lax.mono _ l).trans (Λ.Sections_scalarComap F ..).le⟩

end GaussianFoundations.Points.Flat
