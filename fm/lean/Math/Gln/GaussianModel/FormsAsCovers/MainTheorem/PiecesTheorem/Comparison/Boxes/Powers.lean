import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.BalancedSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ScalarReduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.BandGroundField

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Matrix Powers
open Grand.Volume (Exact)
open Fintype (card)

local notation "I" => ℕ × ℕ × ℕ
variable {K F Λ Λ₀ α β : Type} [OpField K] [OpField F] [Consts K F] [OpField Λ] [OpField Λ₀] [Fintype α] [Fintype β] {B : Ground} {φ : F →+* B.E} {ε r : ℝ} {m : ℕ}

def IsPowerOf {s : B.SplitsAt tripleUltrafilter} (loc : s.ring →+* Λ) (ρ : B.ring →+* Λ₀) : Prop := ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] (a : I → Matrix α β B.ring) (x : Matrix α β s.ring),
  (∀ i j, (x i j).1 = UltraPower.mk tripleUltrafilter (a · i j |>.1)) → Tendsto (fun q => Mx.rk ((a q).map ρ)) tripleUltrafilter (𝓝 (Mx.rk (x.map loc)))

variable (B) in
def constSeq (J : Type) : B.ring →+* B.seqs J := ((Pi.constRingHom J _).comp B.ring.subtype).codRestrict _ fun x => B.mem_seqs.2 fun _ => x.2

theorem isPowerOf_cell (s : B.SplitsAt tripleUltrafilter) {c : B.Cell tripleUltrafilter} (h : c.IsPower) (m) : IsPowerOf (s.loc c m) ((c.ρ m).comp (constSeq B I)) := fun α β _ _ a x e => by
  obtain ⟨J, _, 𝒱, π, c₀, map, h⟩ := h
  obtain ⟨f, h⟩ := h m
  have key (a : I → Matrix α β B.ring) : Tendsto (fun k => Mx.rk ((a (π k)).map ((c₀.ρ m).comp (constSeq B J)))) 𝒱
      (𝓝 (Mx.rk (of fun i j => c.ρ m ⟨(a · i j), B.mem_seqs.2 (a · i j |>.2)⟩))) := by
    have lim (a : J → Matrix α β (Op (c₀.Λ m).L)) : Tendsto (fun k => Mx.rk (a k)) 𝒱 (𝓝 (Mx.rk (of fun i j => UltraPower.mk 𝒱 (a · i j)))) := tendsto_rk_mk 𝒱 fun i j k => a k i j
    exact (lim _).trans_eq (congrArg _ ((Mx.rk_map (φ := f) f.rank_map _).symm.trans (congrArg _ (Matrix.ext fun i j => (h ⟨(a · i j), B.mem_seqs.2 (a · i j |>.2)⟩).symm))))
  rw [show x.map (s.loc c m) = of fun i j => c.ρ m ⟨(a · i j), B.mem_seqs.2 (a · i j |>.2)⟩ from Matrix.ext fun i j => (congrArg (c.loc m) (e i j)).trans (s.loc_mk ⟨_, _⟩)]
  refine Tendsto.mono_left (x := .map π 𝒱) (tendsto_map'_iff.2 ?_) (congrArg Ultrafilter.toFilter map).ge
  exact (key a).congr fun k => tendsto_nhds_unique tendsto_const_nhds (key fun _ => a (π k))

theorem exists_left_of_le {x c : F} (l : ‖c‖ ≤ ‖x * c‖) : ∃ t, t * (x * c) = c := by
  obtain ⟨b, reg, -⟩ := Mx.regular (of fun _ _ : Unit => x * c)
  replace reg : x * c * b () () * (x * c) = x * c := by simpa [mul_apply, mul_assoc] using congrFun₂ reg () ()
  have := norm_frobenius x c (1 - b () () * (x * c))
  rw [mul_one_sub (x * c), ← mul_assoc (x * c), reg, sub_self, norm_zero] at this
  exact ⟨c * b () (), by rw [eq_comm, mul_assoc, ← sub_eq_zero, ← mul_one_sub, ← norm_le_zero_iff]; linarith⟩

namespace IsBezout
variable (h : IsBezout K φ)
include h

theorem exists_proj [DecidableEq α] (z : Matrix α β F) : ∃ w : Matrix β α F, z * w * z = z ∧ ∀ i j, φ ((z * w) i j) ∈ B.ring := by
  cases isEmpty_or_nonempty α; · exact ⟨0, Subsingleton.elim .., isEmptyElim⟩
  obtain ⟨w, reg, -⟩ := Mx.regular z
  obtain ⟨S, v, sq, e⟩ := exists_fold K (1 - z * w)
  generalize ∑ p : α × α, (1 - z * w : Matrix α α F) p.1 p.2 * emb K F (v p) = x at e
  obtain ⟨c, u, mem, small, eq⟩ := h.out x
  obtain ⟨t, inv⟩ : ∃ t, t * (x * emb K F c) = emb K F c := exists_left_of_le (((emb K F).rank_map c).trans_le (small.trans <| by
    rw [← norm_hom φ, ← eq, ← norm_hom φ (x * _)]; exact Laurent.rank_mul_le_left ..))
  have val : φ (t * x) = φ (emb K F c) * u := by rw [_root_.map_mul, ← eq, ← mul_assoc, ← _root_.map_mul, inv]
  have keep : x * (t * x) = x := (AddMonoidHomClass.isometry_of_norm φ (norm_hom φ)).injective (by rw [_root_.map_mul, val, ← mul_assoc, ← _root_.map_mul, eq])
  have const (i j) : φ (S.map (emb K F) i j) ∈ B.ring := h.const _
  generalize S.map (emb K F) = S at sq e const
  replace e : 1 - z * w = S * diagonal (fun _ => x) * S := by rw [← e]; simp only [← mul_assoc, sq, one_mul]; rw [mul_assoc, sq, _root_.mul_one]
  have mul (a b : F) : S * diagonal (fun _ => a) * S * (S * diagonal (fun _ => b) * S) = S * diagonal (fun _ => a * b) * S := by
    rw [← diagonal_mul_diagonal]; simp only [mul_assoc]; rw [← mul_assoc S S, sq, one_mul]
  have π : z * (w * (1 - S * diagonal (fun _ => t * x) * S)) = 1 - S * diagonal (fun _ => t * x) * S := by
    rw [← Matrix.mul_assoc, eq_comm, ← sub_eq_zero, ← one_sub_mul, e, mul_one_sub, mul, keep, sub_self]
  refine ⟨w * (1 - S * diagonal (fun _ => t * x) * S), ?_, ?_⟩ <;> rw [π]
  · rw [← mul, ← e, Matrix.sub_mul, Matrix.mul_assoc _ _ z, Matrix.sub_mul, reg]; simp
  exact sub_mem (one_mem ((B.ring.comap φ).matrix (n := α))) (mul_mem (mul_mem const fun i j => by
    rw [diagonal_apply]; split_ifs; exacts [show φ _ ∈ B.ring from val ▸ mul_mem (h.const c) mem, zero_mem _]) const)

theorem abs_le {s : B.SplitsAt tripleUltrafilter} {R R₀ : Type} [OpField R] [OpField R₀] {loc₀ : s.ring →+* R} {ρ₀ : B.ring →+* R₀} {loc : ℕ → s.ring →+* Λ} {ρ : ℕ → B.ring →+* Λ₀} {J : Finset ℕ}
    {w : ℕ → ℝ} (cell : IsPowerOf loc₀ ρ₀) (tiles : ∀ j ∈ J, IsPowerOf (loc j) (ρ j)) (near : ∀ x : B.ring, x.1 ∈ φ.range → |‖ρ₀ x‖ - ∑ j ∈ J, w j * ‖ρ j x‖| ≤ ε)
    (x : Matrix α β s.ring) (mem : ∀ i j, (x i j).1 ∈ (limHom φ).range) : |Mx.rk (x.map loc₀) - ∑ j ∈ J, w j * Mx.rk (x.map (loc j))| ≤ card (β ⊕ α) * ε := by
  classical
  choose a ea using fun i j => mk₃_surjective.exists.1 (mem i j)
  choose v reg int using fun q => h.exists_proj (fromRows (1 : Matrix β β F) (of (a · · q)))
  simp only [fromRows_mul, Matrix.one_mul, fromRows_ext_iff] at reg int
  let Q : Boxed K F := ⟨B.ring.comap φ, h.const, F, Subring.subtype _, fun _ => le_rfl⟩
  let ι : Q.ring →+* B.ring := φ.restrict _ _ fun _ => id
  let b (q) : Matrix (β ⊕ α) (β ⊕ α) Q.ring := fromRows 0 (of fun i j => ⟨_, int q (.inr i) j⟩)
  let up (a : I → Q.ring) : s.ring := ⟨_, s.mem_ring.2 (s.isLocal ⟨(φ <| a ·), B.mem_seqs.2 (a · |>.2)⟩)⟩
  let V : Matrix β (β ⊕ α) s.ring := of fun i j => up fun q => ⟨_, int q (.inl i) j⟩
  have one : V * fromRows (1 : Matrix β β s.ring) x = (1 : Matrix β β s.ring) := Matrix.ext fun i j => s.ring.subtype_injective <| by
    have e (k) : s.ring.subtype (fromRows 1 x k j) = UltraPower.mk tripleUltrafilter fun q => φ (fromRows (1 : Matrix β β F) (of (a · · q)) k j) := by
      obtain k | k := k
      exacts [by by_cases e : k = j <;> simp [one_apply, e, ← Pi.one_def, ← Pi.zero_def], (ea k j).symm.trans (limHom_mk ..)]
    refine .trans ((map_sum s.ring.subtype ..).trans ?_) (e (.inl i)).symm
    refine (Finset.sum_congr rfl fun k _ => (congrArg ((V i k).1 * ·) (e k)).trans (RingHom.map_mul ..).symm).trans ((map_sum ..).symm.trans (congrArg _ (funext fun q => .trans ?_ (congrArg φ (congrFun₂ (reg q).1 i j)))))
    simp only [mul_apply, map_sum, _root_.map_mul, Finset.sum_apply]; rfl
  have lim {R R₀ : Type} [OpField R] [OpField R₀] {loc : s.ring →+* R} {ρ : B.ring →+* R₀} (k : IsPowerOf loc ρ) :
      Tendsto (fun q => Mx.rk ((b q).map (ρ.comp ι))) tripleUltrafilter (𝓝 (Mx.rk (x.map loc))) := by
    refine (k (b · |>.map ι) ((fromRows (0 : Matrix β α s.ring) (1 : Matrix α α s.ring) * x : Matrix (β ⊕ α) β s.ring) * V) ?_).trans_eq (congrArg _ (le_antisymm ?_ ?_))
    · simp only [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
      rintro (i | i) j
      · simp [b, ← Pi.zero_def]
      refine (map_sum s.ring.subtype ..).trans ((Finset.sum_congr rfl fun k _ => (congrArg (· * _) ((ea i k).symm.trans (limHom_mk ..))).trans (RingHom.map_mul ..).symm).trans
        ((map_sum ..).symm.trans (congrArg _ (funext fun q => ?_))))
      exact (Finset.sum_apply ..).trans ((Finset.sum_congr rfl fun _ _ => (φ.map_mul ..).symm).trans (map_sum φ ..).symm)
    · rw [Matrix.map_mul, Matrix.map_mul]; exact (Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..)
    refine le_trans (le_of_eq ?_) ((Mx.rk_submatrix_le _ Sum.inr id).trans (Mx.rk_mul_le_left _ ((fromRows (1 : Matrix β β s.ring) x).map loc)))
    rw [← Matrix.map_mul, Matrix.mul_assoc, one, Matrix.mul_one, fromRows_mul, Matrix.one_mul]; rfl
  refine le_of_tendsto' ((lim cell).sub (tendsto_finsetSum _ fun j m => (lim (tiles j m)).const_mul _)).abs fun q => ?_
  obtain ⟨c, e⟩ := Q.exists_fold fun _ : Unit => b q
  simp only [e (), mul_left_comm (w _), ← Finset.mul_sum, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (near (ι _) ⟨_, rfl⟩) (Nat.cast_nonneg _)

end IsBezout

variable {L L₂ Ω : Lin} [World L] [Arith L] [World L₂] [Sheaves L₂] [Places L₂] [Tensor Ω] [Complete Ω] [Products Ω] {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω}
  [Exact k] [Wild k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {H : ContainsCurveConstants 𝓡 k σ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {z : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared}

local notation "𝔅" => Banded.ground (H.banded z) count apart

theorem exists_loc (s : (𝔅).SplitsAt tripleUltrafilter) {ρ : (H.banded z).ring →+* Op Ω} (below : (H.banded z).Below r m (‖ρ ·‖)) : ∃ loc : s.ring →+* Up (Op Ω), IsPowerOf (B := 𝔅) loc ρ := by
  let π : (𝔅).seqs I →+* Up (Op Ω) := mk₃.comp (RingHom.pi fun q => ρ.comp ((𝔅).term q))
  obtain ⟨c, power, slow⟩ := (H.banded z).exists_standard count apart tripleUltrafilter
  have spec : Specialises ((𝔅).generic tripleUltrafilter) π := ⟨fun a => le_of_tendsto_of_tendsto' (tendsto_mk₃ _) (UltraPower.tendsto_rank tripleUltrafilter a.1) fun _ => ContainsCurveConstants.rank_le ρ _,
    (s.specialises c m).units, (s.specialises c m).split⟩
  have value (x : s.ring) : ∃ y, Takes ((𝔅).generic tripleUltrafilter) π x.1 y := by
    obtain ⟨⟨a, ea⟩, n, p, d, t, e, sum⟩ := And.intro (UltraPower.mk_surjective tripleUltrafilter x.1) ((s.mem_ring.1 x.2).takes c m).full
    choose u g h mul one _ using fun q => H.doubled.exists_terms z (a q)
    let seq (a : I → (H.banded z).ring) : (𝔅).seqs I := ⟨(a · |>.1), (Ground.mem_seqs _).2 (a · |>.2)⟩
    have eq : x.1 * (𝔅).generic tripleUltrafilter (seq g) = (𝔅).generic tripleUltrafilter (seq h) := ea ▸ (RingHom.map_mul ..).symm.trans (congrArg _ (funext mul))
    replace one : seq u * seq g - seq h = 1 := Subtype.ext (funext fun q => congrArg Subtype.val (one q))
    have inv : (𝔅).generic tripleUltrafilter (seq g) * ((𝔅).generic tripleUltrafilter (seq u) - x.1) = 1 := mul_eq_one_comm.1 (by rw [sub_mul, eq, ← _root_.map_mul, ← map_sub, one, _root_.map_one])
    have unit : IsUnit (c.ρ m (seq g)) := .of_mul_eq_one (∑ j, c.ρ m (seq u * d j - p j) * t j) <| (Finset.mul_sum ..).trans <| .trans (Finset.sum_congr rfl fun j _ => by
      rw [← mul_assoc, ← _root_.map_mul, c.ρ_congr (b := d j) (show (𝔅).generic tripleUltrafilter _ = (𝔅).generic tripleUltrafilter _ by
        rw [_root_.map_mul, map_sub, _root_.map_mul, ← e, ← sub_mul, ← mul_assoc, inv, one_mul])]) sum
    have lim := isPowerOf_cell s power m (fun q => of fun _ _ : Unit => g q) (of fun _ _ => ⟨_, s.mem_ring.2 (s.isLocal (seq g))⟩) fun _ _ => rfl
    replace lim : Tendsto (fun q => (H.banded z).depth m (g q)) tripleUltrafilter (𝓝 1) := (lim.congr fun q => (Mx.rk_unit _).trans (congrFun (slow m).1 (g q))).trans_eq
      (congrArg _ ((Mx.rk_unit _).trans ((congrArg norm (s.loc_mk (seq g))).trans (isUnit_iff_rank.1 unit))))
    obtain ⟨v, ev⟩ : IsUnit (π (seq g)) := isUnit_iff_rank.2 <| (Laurent.rank_le_one _).antisymm <| by
      simpa using! le_of_tendsto_of_tendsto' ((tendsto_mk₃ (ρ <| g ·)).const_sub 1) ((lim.const_sub 1).const_mul r) fun q => (below _).2
    exact ⟨π (seq h) * v⁻¹.1, spec.of_full (n := 1) (t := fun _ => v⁻¹.1) (fun _ => eq) (by simp [← ev]) (by simp [← ev])⟩
  choose f takes using value
  have val (a : (𝔅).seqs I) (x : s.ring) (e : x.1 = UltraPower.mk tripleUltrafilter a.1) : f x = π a := by simpa using (takes x).eq (p := a) (q := 1) (by simpa using! e)
  exact ⟨{ AddMonoidHom.ofMapSub f fun a b => (spec.sub (takes a) (takes b)).unique (takes (a - b)).eq with
    map_one' := (val 1 1 (_root_.map_one _).symm).trans (_root_.map_one _), map_mul' a b := (spec.mul (takes a) (takes b)).unique (takes (a * b)).eq },
    fun α β _ _ a x e => (tendsto_limitMatrix _).trans_eq (congrArg (𝓝 <| Mx.rk ·) (Matrix.ext fun i j => (val ⟨_, (Ground.mem_seqs _).2 (a · i j |>.2)⟩ _ (e i j)).symm))⟩

theorem exists_corank_le {s : (𝔅).SplitsAt tripleUltrafilter} {ρ : (H.banded z).ring →+* Op Ω} {loc : s.ring →+* Λ} (h : IsPowerOf (B := 𝔅) loc ρ) (below : (H.banded z).Below r m (‖ρ ·‖)) :
    ∃ c, ∀ {α : Type} [Fintype α] (x : Matrix α α s.ring), (∀ i j, (x i j).1 ∈ ((𝔅).seqs I).map (UltraPower.mk tripleUltrafilter)) →
      card α - Mx.rk (x.map loc) ≤ |r| * (card α - Mx.rk (x.map (s.loc c m))) := ((H.banded z).exists_standard count apart tripleUltrafilter).imp fun c ⟨power, slow⟩ α _ x mem => by
  choose a int e using mem
  let b (q) : Matrix α α (H.banded z).ring := of fun i j => ⟨a i j q, (Ground.mem_seqs _).1 (int i j) q⟩
  refine le_of_tendsto_of_tendsto' ((h b x (e · · |>.symm)).const_sub _) (((isPowerOf_cell s power m b x (e · · |>.symm)).const_sub _).const_mul _) fun q => ?_
  obtain ⟨w, fold⟩ := Boxed.exists_fold (K := Op k.lin) ⟨(H.banded z).ring, fun a => H.fast_mem (SubField.sup_left ((Volume.const_iff k).2 ⟨a, rfl⟩)), Op Ω, ρ, ContainsCurveConstants.rank_le ρ⟩
    fun _ : Unit => b q
  obtain ⟨y, fold⟩ : ∃ y, ∀ {R : Type} [OpField R] (ρ : (H.banded z).ring →+* R), Mx.rk ((b q).map ρ) = card α * ‖ρ y‖ := ⟨_, fold ()⟩
  have x := fold ρ; have x' := (fold ((c.ρ m).comp (constSeq 𝔅 I))).trans (congrArg _ (congrFun (slow m).1 y))
  have l := (below y).2.trans (mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.2 (Laurent.rank_le_one _)))
  refine (congrArg (_ - ·) x).trans_le (le_trans ?_ (congrArg (fun t => |r| * (card α - t)) x').ge)
  linear_combination (card α : ℝ) * l

end FormsAsCovers.Summit.Prime.Yoneda
