import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Gauge
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Arrows

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Fine

def _root_.FontaineMazurTheory.Traces.Points.ofSet (P : Points) {A : Type} [AddCommGroup A] [Finite A] (K : Set A) : P.Point A :=
  P.noise (gaugeOf K)

theorem _root_.FontaineMazurTheory.Traces.Model.height_ofSet (M : Model) {A : Type} [AddCommGroup A] [Finite A] (K : Set A) :
    M.HeightLE (M.ofSet K) 0 := M.noise_heightLE_infoSubWhole _

namespace Scale

variable {I J : Type*} (S : Scale I) {P : I → Points} {Ω α β A B C : I → Type}
  [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)] [∀ i, AddCommGroup (C i)]

def Represents (x : ∀ i, (P i).Point (A i)) (K : ∀ i, Set (A i)) : Prop :=
  ∃ (α : I → Type) (κ : ∀ i, A i → α i), S.IsGauge κ K ∧ S.Short fun i => dist (x i) ((P i).noise (κ i))

variable {S}

section

variable {X : I → Type*} [∀ i, PseudoMetricSpace (X i)] {x y z : ∀ i, X i} {d : I → ℝ}

theorem Short.of_dist_le (h : S.Short d) (le : ∀ i, dist (x i) (y i) ≤ d i) : S.Short fun i => dist (x i) (y i) :=
  h.mono (fun _ => dist_nonneg) le

theorem short_of_eq (h : ∀ i, x i = y i) : S.Short fun i => dist (x i) (y i) :=
  (S.short_const 0).of_dist_le (by simp [h])

theorem Short.dist_symm (h : S.Short fun i => dist (x i) (y i)) : S.Short fun i => dist (y i) (x i) :=
  h.of_dist_le fun _ => (dist_comm ..).le

theorem Short.dist_trans (h : S.Short fun i => dist (x i) (y i)) (k : S.Short fun i => dist (y i) (z i)) :
    S.Short fun i => dist (x i) (z i) := (h.add k).of_dist_le fun _ => dist_triangle ..

end

variable (P) in
theorem Determines.short {Z : ∀ i, Ω i → α i} {W : ∀ i, Ω i → β i} (h : S.Determines Z W) (h' : S.Determines W Z)
    (hZ : ∀ i, IsUniform (Z i)) (hW : ∀ i, IsUniform (W i)) :
    S.Short fun i => dist ((P i).info (Z i)) ((P i).info (W i)) :=
  let ⟨_, _, hc, h⟩ := h
  let ⟨_, _, hd, h'⟩ := h'
  ((hc.prod hd).small.const_mul 4).mono fun i => (P i).dist_info_sq_le (hZ i) (hW i) _ fun x y e =>
    ⟨h i x y (congrArg Prod.fst e), h' i x y (congrArg Prod.snd e)⟩

variable {x x' : ∀ i, (P i).Point (A i)} {y : ∀ i, (P i).Point (B i)} {K K' : ∀ i, Set (A i)} {L : ∀ i, Set (B i)}
  {θ : ∀ i, A i → B i}

theorem IsGauge.represents {κ : ∀ i, A i → α i} (h : S.IsGauge κ K) : S.Represents (fun i => (P i).noise (κ i)) K :=
  ⟨_, κ, h, short_of_eq fun _ => rfl⟩

theorem IsApprox.represents [BoundedPrimes A] (h : S.IsApprox K) : S.Represents (fun i => (P i).ofSet (K i)) K :=
  h.isGauge.represents

theorem IsAlmostHom.represents_ker {κ : ∀ i, A i → C i} (h : S.IsAlmostHom κ) (uniform : ∀ i, IsUniform (κ i)) :
    S.Represents (fun i => (P i).noise (κ i)) fun i => almostKer (κ i) := (h.isGauge uniform).represents

theorem IsAlmostHom.represents_range {j : ∀ i, C i → A i} (h : S.IsAlmostHom j) (ρ : ∀ i, A i →+ C i)
    (inv : ∀ i b, ρ i (j i b) = b) :
    S.Represents (fun i => (P i).noise fun x => x - j i (ρ i x)) fun i => range (j i) :=
  (h.isGauge_range ρ inv).represents

theorem represents_subgroupPointNoise (K : ∀ i, AddSubgroup (A i)) :
    S.Represents (fun i => (P i).subgroupPointNoise (K i)) fun i => K i := by
  simpa only [almostKer_hom, QuotientAddGroup.ker_mk', Points.subgroupPointNoise_eq] using
    (isAlmostHom (S := S) fun i => QuotientAddGroup.mk' (K i)).represents_ker (P := P) fun _ => isUniform_addMonoidHom _

theorem represents_zero : S.Represents (fun i => (0 : (P i).Point (A i))) fun _ => {0} := by
  simpa using represents_subgroupPointNoise (S := S) (P := P) (A := A) fun _ => ⊥

theorem represents_neg : S.Represents (fun i => (P i).neg (A i)) fun _ => univ := by
  simpa using represents_subgroupPointNoise (S := S) (P := P) (A := A) fun _ => ⊤

namespace Represents

theorem approx (h : S.Represents x K) : S.IsApprox K := let ⟨_, _, h, _⟩ := h; h.approx

theorem near (h : S.Represents x K) (short : S.Short fun i => dist (x i) (x' i)) : S.Represents x' K :=
  let ⟨_, κ, h, s⟩ := h
  ⟨_, κ, h, short.dist_symm.dist_trans s⟩

theorem congr (h : S.Represents x K) (le : S.Maps (fun _ x => x) K K') (ge : S.Maps (fun _ x => x) K' K) :
    S.Represents x K' :=
  let ⟨_, κ, h, s⟩ := h
  ⟨_, κ, h.congr le ge, s⟩

theorem short : S.Represents x K → S.Represents x' K → S.Short fun i => dist (x i) (x' i)
  | ⟨_, _, h, s⟩, ⟨_, _, h', s'⟩ => s.dist_trans <| .dist_trans (by
    simpa using (h.determines_of_maps h' isAlmostHom_id maps_id).short P
      (h'.determines_of_maps h isAlmostHom_id maps_id) h.uniform h'.uniform) s'.dist_symm

theorem sum : S.Represents x K → S.Represents y L → S.Represents (fun i => (P i).sum (x i) (y i)) fun i => K i ×ˢ L i
  | ⟨_, _, h, s⟩, ⟨_, _, h', s'⟩ => ⟨_, _, h.prod h', (s.add s').of_dist_le fun i => by
    rw [(P i).noise_infoSubWhole_prodMap (h.uniform i) (h'.uniform i)]; exact (P i).dist_sum_le ..⟩

theorem image (h : S.Represents x K) {e : ∀ i, A i ≃ B i} (he : S.IsAlmostHom fun i => e i) :
    S.Represents (fun i => (P i).relabel (e i) (x i)) fun i => e i '' K i :=
  let ⟨_, _, h, s⟩ := h
  ⟨_, _, h.image he, s.of_dist_le fun i => by rw [← Points.noise_relabel_infoSubWhole, Points.dist_relabel]⟩

theorem relabel (h : S.Represents x K) {e : ∀ i, A i ≃ B i} (he : S.IsAlmostHom fun i => e i)
    (le : S.Maps (fun i => e i) K L) (ge : S.Maps (fun i => (e i).symm) L K) :
    S.Represents (fun i => (P i).relabel (e i) (x i)) L :=
  (h.image he).congr (Within.of_exists le fun _ x => let ⟨a, mem, e⟩ := x.2; ⟨⟨a, mem⟩, e⟩)
    (by simpa using ge.trans he maps_image)

theorem arrow (h : S.Represents x K) (k : S.Represents y L) (hθ : S.IsAlmostHom θ) (m : S.Maps θ K L) :
    S.Arrow θ x y :=
  have w := within_prod.1 (within_self (S := S) (K := fun i => K i ×ˢ L i))
  ⟨((h.sum k).relabel (e := fun i => shearBy (θ i)) (isAlmostHom_fst.prod (isAlmostHom_snd.add (hθ.comp isAlmostHom_fst)))
    (within_prod.2 ⟨w.1, k.approx.add w.2 (m.within hθ w.1)⟩)
    (within_prod.2 ⟨w.1, k.approx.sub w.2 (m.within hθ w.1)⟩)).short (h.sum k)⟩

theorem isCrudeSubgroup (h : S.Represents x K) : S.IsCrudeSubgroup₂ x :=
  ⟨represents_zero.arrow h isAlmostHom_id h.approx.maps_zero, h.arrow h isAlmostHom_id maps_id,
    h.arrow represents_neg isAlmostHom_id maps_univ⟩

theorem pull {T : Scale J} (h : S.Represents x K) {p : J → I} (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.Represents (fun j => x (p j)) fun j => K (p j) :=
  let ⟨_, _, h, s⟩ := h
  ⟨_, _, h.pull hp, hp s⟩

end Represents

variable (S P Ω) in
theorem bounded_whole [m : S.Moderate Ω] : S.Bounded fun i => ‖(P i).whole (Ω i)‖ ^ 2 := by
  simpa only [Points.norm_whole_sq] using m.bounded

theorem Short.small_mass [S.Moderate Ω] {x y : ∀ i, (P i).Point (Ω i)} (h : S.Short fun i => dist (x i) (y i)) :
    S.Small fun i => |(P i).mass (x i) - (P i).mass (y i)| :=
  (h.mul (S.bounded_whole P Ω)).mono fun i => ((P i).abs_mass_sub_le ..).trans_eq (mul_comm ..)

theorem Short.small_norm_sq {x y : ∀ i, (P i).Point (Ω i)} (h : S.Short fun i => dist (x i) (y i))
    (bounded : S.Bounded fun i => ‖y i‖ ^ 2) : S.Small fun i => |‖x i‖ ^ 2 - ‖y i‖ ^ 2| :=
  (h.small.add ((h.mul bounded).const_mul 2)).mono fun i => by
    have := abs_le.1 (by simpa using (P i).innerPairing.abs_norm_sub_le_pairingDist (x i) (y i) : |‖x i‖ - ‖y i‖| ≤ dist (x i) (y i))
    have : 0 ≤ ‖y i‖ := EuclideanCone.norm_nonneg _
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)], by nlinarith⟩

theorem Short.bounded_norm_sq {x y : ∀ i, (P i).Point (Ω i)} (h : S.Short fun i => dist (x i) (y i))
    (bounded : S.Bounded fun i => ‖y i‖ ^ 2) : S.Bounded fun i => ‖x i‖ ^ 2 :=
  ((h.small_norm_sq bounded).bounded.add bounded).mono fun _ => sub_le_iff_le_add.1 (le_abs_self _)

theorem bounded_log_ncard [m : S.Moderate A] (K : ∀ i, Set (A i)) : S.Bounded fun i => log (K i).ncard :=
  m.bounded.mono fun _ => log_natCast_mono (ncard_le_card _)

theorem Represents.mass [S.Moderate A] (h : S.Represents x K) :
    S.Small fun i => |(P i).mass (x i) + log (K i).ncard| :=
  let ⟨_, _, h, s⟩ := h
  (s.small_mass.add h.size).mono fun i => by rw [(P i).mass_noise (h.uniform i)]; grind

theorem Represents.norm_sq (h : S.Represents x K) (bounded : S.Bounded fun i => log (K i).ncard) :
    S.Small fun i => |‖x i‖ ^ 2 - log (K i).ncard| := by
  obtain ⟨_, κ, h, s⟩ := h
  have size := h.size
  simp only [← fun i => (P i).norm_noise_sq (h.uniform i)] at size
  exact ((s.small_norm_sq ((size.bounded.add bounded).mono fun _ => sub_le_iff_le_add.1 (le_abs_self _))).add
    size).mono fun _ => abs_sub_le ..

theorem Represents.bounded [S.Moderate A] (h : S.Represents x K) : S.Bounded fun i => ‖x i‖ ^ 2 :=
  ((h.norm_sq (bounded_log_ncard K)).bounded.add (bounded_log_ncard K)).mono fun _ =>
    sub_le_iff_le_add.1 (le_abs_self _)

end Scale

end FontaineMazurTheory.Fine
