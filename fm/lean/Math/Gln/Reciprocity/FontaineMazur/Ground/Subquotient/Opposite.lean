import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.DualBundle
import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.DualTensor

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

variable {Λ Λ' : DepthSpace}

theorem Bundle.exists_dual (E : Bundle Λ) : ∃ F, Nonempty (Dual E F) := ⟨_, ⟨DualBundle.dual E⟩⟩

def Bundle.op (E : Bundle Λ) : Bundle Λ := E.exists_dual.choose

def Bundle.dual (E : Bundle Λ) : Dual E E.op := E.exists_dual.choose_spec.some

instance (E : Bundle Λ) [E.IsNeutral] : E.op.IsNeutral := E.dual.isNeutral

@[simp] theorem Bundle.dim_op (E : Bundle Λ) : E.op.dim = E.dim := E.dual.dim_eq

section

variable {E F P E' F' P' : Bundle Λ}

structure DualEmbedding (a : Dual E E') (b : Dual F F') (e : Embedding E F) (e' : Embedding E' F') : Prop where
  sub : ∀ S, e'.sub (a.sub S) = b.sub (e.sub S)
  lat : ∀ Y, e'.lat (a.lat Y) = b.lat (e.lat Y)

structure DualTensor (a : Dual E E') (b : Dual F F') (c : Dual P P') (t : Tensor E F P)
    (t' : Tensor E' F' P') : Prop where
  left : ∀ S, t'.left (a.sub S) = c.sub (t.left S)
  right : ∀ T, t'.right (b.sub T) = c.sub (t.right T)
  lat : ∀ Y Z, t'.lat (a.lat Y) (b.lat Z) = c.lat (t.lat Y Z)

theorem DualEmbedding.symm {a : Dual E E'} {b : Dual F F'} {e e'} (h : DualEmbedding a b e e') :
    DualEmbedding a.symm b.symm e' e :=
  ⟨fun S => b.sub.injective (by simp [← h.sub]), fun Y => b.lat.injective (by simp [← h.lat])⟩

theorem DualTensor.symm {a : Dual E E'} {b : Dual F F'} {c : Dual P P'} {t t'} (h : DualTensor a b c t t') :
    DualTensor a.symm b.symm c.symm t' t :=
  ⟨fun S => c.sub.injective (by simp [← h.left]), fun S => c.sub.injective (by simp [← h.right]),
    fun Y Z => c.lat.injective (by simp [← h.lat])⟩

theorem Embedding.exists_dual (e : Embedding E F) (a : Dual E E') (b : Dual F F') :
    ∃ e', DualEmbedding a b e e' :=
  ⟨e.onDuals a b, a.conj_sub b _, by simp [Embedding.onDuals, Dual.latConj_apply]⟩

theorem Tensor.exists_dual (t : Tensor E F P) (a : Dual E E') (b : Dual F F') (c : Dual P P') :
    ∃ t', DualTensor a b c t t' :=
  ⟨t.onDuals a b c, a.conj_sub c _, b.conj_sub c _, by simp [Tensor.onDuals]⟩

end

structure GroundDual (G H : Ground Λ) extends Dual G.toBundle H.toBundle where
  rename : ∀ f, DualEmbedding toDual toDual (G.rename f) (H.rename f)
  tensor : DualTensor toDual toDual toDual G.tensor H.tensor

@[simps] def GroundDual.symm {G H : Ground Λ} (d : GroundDual G H) : GroundDual H G :=
  ⟨d.toDual.symm, fun f => (d.rename f).symm, d.tensor.symm⟩

theorem Ground.exists_dual (G : Ground Λ) : ∃ H, Nonempty (GroundDual G H) := by
  obtain ⟨F, ⟨d⟩⟩ := G.toBundle.exists_dual
  choose e he using fun f => (G.rename f).exists_dual d d
  obtain ⟨t, ht⟩ := G.tensor.exists_dual d d d
  have sub := fun f => (he f).sub
  have lat := fun f => (he f).lat
  refine ⟨⟨F, d.isNeutral, d.dim_eq.trans G.dim_eq, e, ?_, fun f g => ?_, t, ?_, ?_, ?_, fun h₁ h₂ => ?_,
    fun h₁ h₂ => ?_, fun h₁ h₂ h₃ => ?_, fun n pos => ?_⟩, ⟨d, he, ht⟩⟩
  · simp [Embedding.ext_iff, DFunLike.ext_iff, d.sub.surjective.forall, d.lat.surjective.forall, sub, lat]
  · simp [Embedding.ext_iff, DFunLike.ext_iff, d.sub.surjective.forall, d.lat.surjective.forall, sub, lat,
      G.rename_trans]
  · simp [DFunLike.ext_iff, d.sub.surjective.forall, sub, ht.left, G.left_eq]
  · simp [DFunLike.ext_iff, d.sub.surjective.forall, sub, ht.right, G.right_eq]
  · simp only [d.lat.surjective.forall, ← d.lat_o, lat, ht.lat, G.lat_unit, implies_true]
  · simp only [d.lat.surjective.forall, lat, ht.lat, G.lat_natural h₁ h₂, implies_true]
  · simp only [d.lat.surjective.forall, lat, ht.lat, G.lat_comm h₁ h₂, implies_true]
  · simp only [d.lat.surjective.forall, lat, ht.lat, G.lat_assoc h₁ h₂ h₃, implies_true]
  · obtain ⟨c, hc⟩ := G.exists_constants n pos
    obtain ⟨p, bot, top, sup, inf, rank⟩ := exists_perp n
    refine ⟨⟨⟨⟨fun V => d.sub (c (p V)), by simp [sup, d.sub_inf]⟩, by simp [inf, d.sub_sup]⟩, by simp [top],
      by simp [bot]⟩, fun V => ⟨(d.val_sub _).trans ?_, d.degGE_sub.2 (hc _).2⟩⟩
    rw [(hc _).1, G.dim_eq, sub_eq_iff_eq_add, ← add_div, ← Nat.cast_add, rank, div_self (by positivity)]

def Ground.op (G : Ground Λ) : Ground Λ := G.exists_dual.choose

def Ground.dual (G : Ground Λ) : GroundDual G G.op := G.exists_dual.choose_spec.some

namespace Scales

variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'}
  {E F : ∀ i, Bundle (Λs i)} {E' F' : Bundle Λ'}

theorem IsTame.dual [c.IsTame E] (d : ∀ i, Dual (E i) (F i)) : c.IsTame F := by
  refine ⟨by simpa only [(d _).dim_eq] using IsTame.dim_le (c := c) (E := E), fun ε pos => ?_⟩
  refine (IsTame.deg_le (c := c) (E := E) ε pos).imp fun t h => h.mono fun i h S hS => ?_
  obtain ⟨S, rfl⟩ := (d i).sub.surjective S
  rw [Dual.finDeg_sub] at hS
  rw [(d i).deg_sub hS, (d i).deg_top, (d i).dim_eq, Dual.val_sub]
  exact ⟨by linarith [(h S hS).2], by linarith [(h S hS).1]⟩

structure DualLimit (d : ∀ i, Dual (E i) (F i)) (d' : Dual E' F') (L : c.BundleLimit D E E')
    (M : c.BundleLimit D F F') : Prop where
  sub : ∀ {S S'}, M.SubLim (fun i => (d i).sub (S i)) (d'.sub S') ↔ L.SubLim S S'
  lat : ∀ {Y Y'}, M.LatLim (fun i => (d i).lat (Y i)) (d'.lat Y') ↔ L.LatLim Y Y'

theorem BundleLimit.exists_dual [c.IsTame E] (L : c.BundleLimit D E E') (d : ∀ i, Dual (E i) (F i))
    (d' : Dual E' F') : ∃ M, DualLimit d d' L M :=
  ⟨L.onDuals (fun i => (d i).symm) d'.symm, by simp [BundleLimit.onDuals], by simp [BundleLimit.onDuals]⟩

theorem GroundLimit.exists_dual {G H : ∀ i, Ground (Λs i)} {G' H' : Ground Λ'} (L : c.GroundLimit D G G')
    (d : ∀ i, GroundDual (G i) (H i)) (d' : GroundDual G' H') :
    ∃ M : c.GroundLimit D H H', DualLimit (fun i => (d i).toDual) d'.toDual L.toBundleLimit M.toBundleLimit := by
  have sub {Λ : DepthSpace} {G H : Ground Λ} (d : GroundDual G H) (f) := (d.rename f).symm.sub
  have lat {Λ : DepthSpace} {G H : Ground Λ} (d : GroundDual G H) (f) := (d.rename f).symm.lat
  have left {Λ : DepthSpace} {G H : Ground Λ} (d : GroundDual G H) := d.tensor.symm.left
  have right {Λ : DepthSpace} {G H : Ground Λ} (d : GroundDual G H) := d.tensor.symm.right
  have mul {Λ : DepthSpace} {G H : Ground Λ} (d : GroundDual G H) := d.tensor.symm.lat
  refine ⟨⟨L.toBundleLimit.onDuals (fun i => (d i).toDual.symm) d'.toDual.symm, fun f => ⟨fun h => ?_, fun h => ?_⟩,
    fun h => ?_, fun h => ?_, fun h k => ?_⟩, by simp [BundleLimit.onDuals], by simp [BundleLimit.onDuals]⟩
  · simpa only [BundleLimit.onDuals, sub] using (L.rename f).sub h
  · simpa only [BundleLimit.onDuals, lat] using (L.rename f).lat h
  · simpa only [BundleLimit.onDuals, left] using L.tensor.left h
  · simpa only [BundleLimit.onDuals, right] using L.tensor.right h
  · simpa only [BundleLimit.onDuals, mul] using L.tensor.lat h k

end Scales

theorem GroundDual.exists_isIteratedLimit_groundDual {G H : Ground Λ} (d : GroundDual G H) {H' : Ground Λ'} {φ}
    (h : H.IsIteratedLimit H' φ) : ∃ G' : Ground Λ', G.IsIteratedLimit G' φ ∧ Nonempty (GroundDual H' G') := by
  induction h with
  | refl => exact ⟨G, .refl, ⟨d.symm⟩⟩
  | limit L one_le lim _ ih =>
    choose Gs later ds using ih
    obtain ⟨M, -⟩ := L.exists_dual (fun i => (ds i).some) (Ground.dual _)
    exact ⟨_, .limit (later := later) M one_le lim, ⟨Ground.dual _⟩⟩

end FontaineMazurTheory
