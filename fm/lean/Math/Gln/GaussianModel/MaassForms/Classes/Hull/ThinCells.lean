import Gln.GaussianModel.MaassForms.Classes.Hull.Transport

noncomputable section
namespace Maass.Product
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function
open Hull

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [DecidableEq ι] {V : Product Ω ι} {s : Finset ι} {X : Sys Ω} {N A : Ω.Sub Unit} {a : ι → ℝ} {i : ι}
  {Λ η : ℝ} {T : Frame Ω (V.curve i).G (V.curve i).P} {I : Profile (V.curve i).G → Ω.Sub Unit}

theorem Hull.tendsto_of_near {G : HaarGroup} {f : Profile G → ℝ} {u w : ℝ} (F : (ι → ℝ) → ℝ) (k : i ∈ s) (u0 : 0 < u) (p : 0 < a i + w)
    (le : ∀ a b c : ι → ℝ, 1 ≤ c → (∀ i, a i ≤ c i * b i) → F a ≤ (∏ i ∈ s, c i) * F b)
    (h : ∀ η > 0, ∀ᶠ α in thin G, |f α - u * α.mass * F (a + Pi.single i (w - α.mass))| ≤ η * (u * α.mass)) :
    Tendsto (fun α => f α / (u * α.mass)) (thin G) (𝓝 (F (a + Pi.single i w))) := by
  have t : Tendsto (fun α : Profile G => F (a + Pi.single i (w - α.mass))) (thin G) (𝓝 (F (a + Pi.single i w))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun α => (a i + w - α.mass) / (a i + w) * F (a + Pi.single i w))
      (by simpa [p.ne'] using (((tendsto_mass_thin (G := G)).const_sub (a i + w)).div_const (a i + w)).mul_const (F (a + Pi.single i w)))
      tendsto_const_nhds ?_ (.of_forall fun α => by simpa using le _ _ 1 le_rfl fun j => by by_cases e : j = i <;> simp [e])
    filter_upwards [tendsto_mass_thin.eventually_lt_const p] with α l
    replace l := sub_pos.2 l
    rw [← inv_div, inv_mul_le_iff₀ (by positivity)]
    simpa [k] using le (a + Pi.single i w) (a + Pi.single i (w - α.mass)) (Pi.mulSingle i ((a i + w) / (a i + w - α.mass)))
      (by simp [one_le_div l]) fun j => by by_cases e : j = i <;> simp [e, ← add_sub_assoc, l.ne']
  refine t.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η q => ?_)
  filter_upwards [h η q, thin_mass_pos] with α h p
  have r := mul_pos u0 p
  rwa [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_dist, dist_comm, Real.dist_eq, div_sub' r.ne', abs_div, abs_of_pos r, div_le_iff₀ r]

section
variable (m : T ∈ V.frames i) (w : 0 < T.width) (p : 0 < a i)
include m w p

theorem tendsto_hilbertOn_cell (h : i ∈ s) (n : V.const N) (x : V.field A) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A) :
    Tendsto (fun α : Profile _ => V.hilbertOn s (N ⊓ T.K 0) (A ⊔ T.K (α.about (V.pt i))) a / (T.unit * α.mass)) (thin _)
      (𝓝 (V.hilbertOn s N A (a + Pi.single i T.width))) :=
  tendsto_of_near _ h T.unit_pos (add_pos p w) (fun _ _ _ => hilbertOn_le_prod n x) fun _ q => (thin_transport m w h p q).mono fun _ ⟨_, f, t⟩ =>
    f.hilbertOn_eq n x o o' ▸ t N _ n o (by inside) le_sup_right

theorem tendsto_hullOn_cell (h : i ∈ s) (n : V.const N) (l : 0 ≤ Λ) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A) :
    Tendsto (fun α : Profile _ => V.hullOn s (N ⊓ T.K 0) (A ⊔ T.K (α.about (V.pt i))) a Λ / (T.unit * α.mass)) (thin _)
      (𝓝 (V.hullOn s N A (a + Pi.single i T.width) Λ)) := by
  refine tendsto_of_near (V.hullOn s N A · Λ) h T.unit_pos (add_pos p w) (fun _ _ c p q => (hullOn_mono n l n le_rfl le_rfl
    (le_mul_of_one_le_left l (Finset.one_le_prod₀ fun i _ => p i))).trans (hullOn_le_prod n l p q)) fun η q => ?_
  filter_upwards [thin_transport m w h p q] with α ⟨E, f, t⟩
  have := f.const
  have key {M M' : Ω.Sub Unit} {a b r} (n : V.const M) (n' : V.const M')
      (k : ∀ B, V.field B → T.K (α.about (V.pt i)) ≤ B → V.hilbertOn s M B a - V.hilbertOn s M' B b ≤ r) :
      V.hullOn s M (A ⊔ T.K (α.about (V.pt i))) a Λ - V.hullOn s M' (A ⊔ T.K (α.about (V.pt i))) b Λ ≤ r := by
    refine sub_le_comm.1 (le_hullOn fun B y => ?_)
    grw [hullOn_le n l (Class.sup _ y (V.fieldOn_K m h α)), excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, ← k (B ⊔ T.K (α.about (V.pt i))) (by inside) le_sup_right]
    linarith [hilbertOn_mono (s := s) (a := b) (A := B ⊔ T.K (α.about (V.pt i))) (A' := B) n' (by inside) n' (by inside) le_rfl (by order)]
  rw [← f.hullOn_eq n l o o']
  simp only [abs_sub_le_iff] at t ⊢
  exact ⟨key (by inside) (by inside) fun B y k => (t N B n o y k).1, key (by inside) (by inside) fun B y k => (t N B n o y k).2⟩

end

namespace Hull

variable (V) in
def along (s : Finset ι) (X : Sys Ω) (a : ι → ℝ) (Λ : ℝ) : ℝ := V.hullOn s X.source X.kernel a Λ / X.rank

theorem along_sys (n : V.const N) (l : 0 ≤ Λ) : along V s (sys N A) a Λ = V.hullOn s N A a Λ / exc N A := by
  obtain ⟨g, e, f⟩ := Sys.exists_perm N A
  rw [along, e, f, hullOn_perm n l, Sys.rank_sys]

theorem along_empty (x : X.Over V.const V.field) (l : 0 ≤ Λ) : along V ∅ X a Λ = X.hull V.const Λ := congrArg (· / _) (hullOn_empty x.source l)

theorem along_univ [Fintype ι] (x : X.Over V.const V.field) (l : 0 ≤ Λ) : along V .univ X a Λ = V.hull X a Λ :=
  (hull_sys x.source x.kernel l a).symm.trans (by simp)

variable (V i T I) in
structure IsKernel : Prop where
  mem : T ∈ V.frames i
  pos : 0 < T.width
  field (α) : V.fieldOn {i} (I α)
  onSites (α) : On T.sites (I α)
  ge (α : Profile _) : T.K (α.about (V.pt i)) ≤ I α
  le (α) : I α ≤ T.K 0
  tendsto : Tendsto (fun α => exc (I α) (T.K (α.about (V.pt i))) / (T.unit * α.mass)) (thin _) (𝓝 0)

theorem isKernel (m : T ∈ V.frames i) (w : 0 < T.width) : IsKernel V i T fun α => T.K (α.about (V.pt i)) :=
  ⟨m, w, V.fieldOn_K m rfl, fun _ => T.on_K _, fun _ => le_rfl, fun _ => T.K_le _, by simp⟩

namespace IsKernel
variable (h : IsKernel V i T I)
include h

theorem tendsto_rank : Tendsto (fun α => exc (T.K 0) (I α) / (T.unit * α.mass)) (thin _) (𝓝 1) := by
  refine (sub_zero (1 : ℝ) ▸ h.tendsto.const_sub 1).congr' ((exists_fills h.mem h.pos).choose_spec.2.2.mono fun α ⟨_, _, f⟩ => ?_)
  have := Hulls.exc_sup_eq_sub_of_le (h.le α) (T.K (α.about (V.pt i)))
  rw [sup_of_le_right (h.ge α), f.excess_kernel_about_eq] at this
  simp [this, sub_div, (mul_pos T.unit_pos f.pos).ne']

theorem «over» : ∀ᶠ α in thin _, (sys (T.K 0) (I α)).Over V.const (V.fieldOn {i}) := (h.tendsto_rank.eventually_ne one_ne_zero).mono fun α p =>
  Sys.over_sys.2 ⟨V.const_K_zero h.mem, h.field α, (exc_nonneg ..).lt_of_ne' (div_ne_zero_iff.1 p).1⟩

theorem tendsto_along {c : Profile _ → ℝ} {r} (p : ∀ᶠ α in thin _, 0 < c α) (n : V.const N) (l : 0 ≤ Λ) (o : On T.sitesᶜ N) (o' : On T.sitesᶜ A)
    (t : Tendsto (fun α => c α * V.hullOn s (N ⊓ T.K 0) (A ⊔ T.K (α.about (V.pt i))) a (Λ / c α) / (T.unit * α.mass)) (thin _) (𝓝 r)) :
    Tendsto (fun α => c α * along V s (sys N A * sys (T.K 0) (I α)) a (Λ / c α)) (thin _) (𝓝 (r / exc N A)) := by
  have := h.mem; have := T.unit_pos
  have t' : Tendsto (fun α => c α * V.hullOn s (N ⊓ T.K 0) (A ⊔ I α) a (Λ / c α) / (T.unit * α.mass)) (thin _) (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using t.sub (h.tendsto.const_mul Λ)) t ?_ ?_ <;> filter_upwards [p, thin_mass_pos] with α _ _
    · grw [hullOn_le_add (by inside) (by positivity) (A ⊔ T.K _) (A ⊔ I α), inf_le_right (b := A ⊔ I α), excess_sup_sup, excess_self₃]
      field_simp; linarith
    · grw [hullOn_le_add (by inside) (by positivity) (A ⊔ I α) (A ⊔ T.K (α.about (V.pt i))), excess_eq_zero₂.2 (inf_le_right.trans (sup_le_sup_left (h.ge α) A))]
      simp
  refine (div_one r ▸ (t'.div h.tendsto_rank one_ne_zero).div_const (exc N A)).congr' ?_
  filter_upwards [p, thin_mass_pos] with α _ _
  have := h.onSites α
  rw [sys_mul o o' (by apart) (by apart), along_sys (by inside) (by positivity), excess_inf_sup_of_on_compl₂ o o' (by apart) (by apart), Pi.div_apply]; field_simp

theorem tendsto_insert (k : i ∉ s) (e : T.width = a i) (x : X.Over V.const V.field) (l : 0 ≤ Λ) :
    Tendsto (fun α => α.mass * along V s (X * sys (T.K 0) (I α)) a (Λ / α.mass)) (thin _) (𝓝 (along V (insert i s) X a Λ)) := by
  obtain ⟨N, A, o, o', rfl⟩ := exists_off X T
  have n := (Sys.over_sys.1 x).1
  rw [along_sys n l]
  exact h.tendsto_along thin_mass_pos n l o o' ((tendsto_hullOn_insert h.mem h.pos n o o' k e l).congr' (thin_mass_pos.mono fun _ _ => by field_simp))

theorem tendsto_hull [Fintype ι] (p : 0 < a i) (x : X.Over V.const V.field) (l : 0 ≤ Λ) :
    Tendsto (fun α => V.hull (X * sys (T.K 0) (I α)) a Λ) (thin _) (𝓝 (V.hull X (a + Pi.single i T.width) Λ)) := by
  obtain ⟨N, A, o, o', rfl⟩ := exists_off X T
  have n := (Sys.over_sys.1 x).1
  rw [← along_univ x l, along_sys n l]
  refine (h.tendsto_along (c := 1) (s := .univ) (a := a) (by simp) n l o o' (by simpa using tendsto_hullOn_cell h.mem h.pos p (Finset.mem_univ i) n l o o')).congr' ?_
  exact h.over.mono fun _ y => by simpa using along_univ (x.mul (y.mono le_rfl (V.fieldOn_le _))) l

end IsKernel
end Hull

variable (m : T ∈ V.frames i) (w : 0 < T.width) (p : 0 < a i) [Fintype ι]
include m w p

theorem tendsto_hilbert_cell (x : X.Over V.const V.field) :
    Tendsto (fun α => V.hilbert (X * V.cell i T α) a) (thin _) (𝓝 (V.hilbert X (a + Pi.single i T.width))) := by
  obtain ⟨N, A, o, o', rfl⟩ := exists_off X T
  obtain ⟨n, x, -⟩ := Sys.over_sys.1 x
  rw [hilbert_sys n x]
  refine ((tendsto_hilbertOn_cell m w p (Finset.mem_univ i) n x o o').div_const _).congr' ?_
  filter_upwards [(exists_fills m w).choose_spec.2.2] with α ⟨_, _, f⟩
  rw [cell, sys_mul o o' (by apart) (by apart), hilbert_sys (by inside) (by inside), excess_inf_sup_of_on_compl₂ o o' (by apart) (by apart), f.excess_kernel_about_eq]; ring

theorem tendsto_hull_cell (x : X.Over V.const V.field) (l : 0 ≤ Λ) :
    Tendsto (fun α => V.hull (X * V.cell i T α) a Λ) (thin _) (𝓝 (V.hull X (a + Pi.single i T.width) Λ)) := (isKernel m w).tendsto_hull p x l

end Maass.Product
