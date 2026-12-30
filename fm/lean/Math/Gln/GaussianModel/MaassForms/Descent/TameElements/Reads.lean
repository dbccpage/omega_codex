import Gln.GaussianModel.MaassForms.Descent.TameElements.Oscillation

namespace Maass.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω k₀ : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor k₀] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P}
  {v : C.Var} {ι κ : Type} [Finite ι] [Finite κ] {j : SitedFieldEmbedding k₀ Ω} {x : P} {b b' : G → k₀.Sub ι} {φ : Frobenius k₀}

instance Elements.neBot_farAt : (farAt G x).NeBot := comap_neBot_iff_frequently.2 (Points.unbounded x)

namespace Reads
variable {A A' : Ω.Sub ι}

theorem of_le {Y : P → Ω.Sub ι} {u : G → ℝ} (a : v.field A) (t : Tendsto (fun y => dist (v.val y A) (Y y)) (far G P) (𝓝 0))
    (z : Tendsto u (farAt G x) (𝓝 0)) (l : ∀ g, dist (Y (g • x)) (j (b g)) ≤ u g) : Reads v j x A b :=
  ⟨a, squeeze_zero (fun _ => dist_nonneg) (fun g => (dist_triangle _ (Y (g • x)) _).trans (add_le_add le_rfl (l g)))
    (add_zero (0 : ℝ) ▸ (t.comp tendsto_comap).add z)⟩

theorem of_const {X : k₀.Sub ι} (c : v.const (j X)) : Reads v j x (j X) fun _ => X := ⟨v.const_le c, by simp [v.val_const _ c]⟩

variable (h : Reads v j x A b)
include h

protected theorem inf (h' : Reads v j x A' b') : Reads v j x (A ⊓ A') fun g => b g ⊓ b' g :=
  of_le (v.field.inf h.1 h'.1) (v.tendsto_val_inf h.1 h'.1) (add_zero (0 : ℝ) ▸ h.2.add h'.2) fun _ => by rw [Hom.map_inf]; exact dist_inf_inf ..

protected theorem map (f : Mat ι κ) : Reads v j x (A.map f) fun g => (b g).map f :=
  of_le (v.field.map h.1) (v.tendsto_val_map h.1 f) h.2 fun _ => by rw [Hom.map_map]; exact dist_map_le ..

protected theorem comap (f : Mat κ ι) : Reads v j x (A.comap f) fun g => (b g).comap f :=
  of_le (v.field.comap h.1) (v.tendsto_val_comap h.1 f) h.2 fun _ => by rw [Hom.map_comap]; exact dist_comap_le ..

protected theorem perm (σ) : Reads v j x (perm σ A) fun g => perm σ (b g) :=
  ⟨v.field.perm_mem σ h.1, by simpa only [(v.val _).map_perm σ h.1, j.map_perm, Emb.dist_eq] using h.2⟩

protected theorem tr (u : G) : Reads v j x (v.tr u A) fun g => b (u * g) := by
  have : Tendsto (u * ·) (farAt G x) (farAt G x) :=
    tendsto_comap_iff.2 (((tendsto_smul_far u).comp tendsto_comap).congr fun g => (mul_smul u g x).symm)
  exact ⟨v.field_tr u h.1, (h.2.comp this).congr fun g => by simp [v.val_tr _ _ h.1, mul_smul]⟩

theorem tendsto_rk : Tendsto (fun g => rk (b g)) (farAt G x) (𝓝 (rk A)) := tendsto_iff_dist_tendsto_zero.2 <|
  squeeze_zero (fun _ => dist_nonneg) (fun g => by
    simpa [(v.val _).rk_eq h.1, Real.dist_eq, abs_sub_comm] using abs_rk_sub_le (v.val (g • x) A) (j (b g))) h.2

end Reads

namespace IsCoordinate
variable {A A' : ℤ → Ω.Sub ι}

theorem of_const (c : ∀ X : k₀.Sub ι, v.const (j X)) (X : k₀.Sub ι) : IsCoordinate v j φ x (fun n => j (φ.pow n X)) fun _ => X :=
  ⟨fun _ => .of_const (c _), fun _ => (v.const_iff.1 (c _)).1, ⟨0, by simp [(v.const_iff.1 (c _)).2]⟩, .of_const fun _ => c _⟩

variable (h : IsCoordinate v j φ x A b)
include h

protected theorem inf (h' : IsCoordinate v j φ x A' b') : IsCoordinate v j φ x (fun n => A n ⊓ A' n) fun g => b g ⊓ b' g :=
  let ⟨c, l⟩ := h.ht_le; let ⟨c', l'⟩ := h'.ht_le
  ⟨fun n => by simpa using (h.reads n).inf (h'.reads n), fun n => v.Subbundle₃.inf (h.bdl n) (h'.bdl n),
    ⟨c + c', fun n => by linarith [l n, l' n, v.ht_sup_inf (h.bdl n) (h'.bdl n), v.ht_nonneg (v.Subbundle₃.sup (h.bdl n) (h'.bdl n))]⟩,
    h.equicontinuous.inf (fun _ => h.bdl _) h'.equicontinuous fun _ => h'.bdl _⟩

protected theorem map (f : Mat ι κ) : IsCoordinate v j φ x (fun n => (A n).map f) fun g => (b g).map f :=
  ⟨fun n => by simpa using (h.reads n).map f, fun n => v.Subbundle₃.map (h.bdl n),
    h.ht_le.imp fun _ l n => by linarith [l n, v.ht_exact (h.bdl n) f, v.ht_nonneg (v.Subbundle₃.inf (h.bdl n) (v.Subbundle₃.comap (f := f) v.Subbundle₃.bot))],
    h.equicontinuous.map (fun _ => h.bdl _) f⟩

protected theorem comap (f : Mat κ ι) : IsCoordinate v j φ x (fun n => (A n).comap f) fun g => (b g).comap f :=
  ⟨fun n => by simpa using (h.reads n).comap f, fun n => v.Subbundle₃.comap (h.bdl n), h.ht_le.imp fun _ l n => (v.ht_comap_le (h.bdl n) f).trans (l n),
    h.equicontinuous.comap (fun _ => h.bdl _) f⟩

protected theorem perm (σ) : IsCoordinate v j φ x (fun n => perm σ (A n)) fun g => perm σ (b g) :=
  ⟨fun n => by simpa using (h.reads n).perm σ, by simpa using h.bdl, by simpa using h.ht_le, h.equicontinuous.perm (fun _ => h.bdl _) σ⟩

protected theorem tr (u : G) : IsCoordinate v j φ x (fun n => v.tr u (A n)) fun g => b (u * g) :=
  ⟨fun n => (h.reads n).tr u, fun n => v.subbundle_translate u (h.bdl n), by simpa only [v.ht_tr u (h.bdl _).1] using h.ht_le,
    h.equicontinuous.tr (fun _ => h.bdl _) u⟩

theorem frob (m : ℤ) : IsCoordinate v j φ x (fun n => A (n + m)) fun g => φ.pow m (b g) :=
  let ⟨c, l⟩ := h.ht_le
  ⟨fun n => by simpa only [φ.pow_add] using h.reads (n + m), fun _ => h.bdl _,
    ⟨c * φ.q ^ m, fun n => (l _).trans_eq (by rw [zpow_add₀ (one_pos.trans φ.one_lt).ne']; ring)⟩,
    h.equicontinuous.of_eventually (fun _ => (h.bdl _).1) <| (eventually_ge_atTop m.natAbs).mono fun n l => ⟨(n + m).toNat, congrArg A (by omega)⟩⟩

theorem tendsto_rk (n) : Tendsto (fun g => rk (b g)) (farAt G x) (𝓝 (rk (A n))) := by simpa using (h.reads n).tendsto_rk

end IsCoordinate
end Maass.Descent
