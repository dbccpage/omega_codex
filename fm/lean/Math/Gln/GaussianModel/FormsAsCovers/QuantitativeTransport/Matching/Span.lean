import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.CodePigeonhole
import Gln.GaussianModel.AllRanks.Transport.GenericPoints
import Gln.GaussianModel.AllRanks.Code.Hard

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Maass Lin.Sub Grand.Transport
open scoped Pointwise

variable {K ι κ : Type} [OpField K] [Finite ι] [Finite κ] {S S' : Set (ι → K)} {X Y : (lin K).Sub ι} {u x : ι → K} {T : Set Site} {R : ℕ}

def dg (u : ι → K) : (lin K).Map ι ι := diag fun i => toOp K (u i)

@[simp] theorem operator_coe_apply_eq : DFunLike.coe (α := no_index _) (β := no_index _) (dg u) x = u * x := rfl

def times (S : Set (ι → K)) (X : (lin K).Sub ι) : (lin K).Sub ι := spread (fun u i => toOp K (u i)) S X

theorem times_le : times S X ≤ Y ↔ ∀ u ∈ S, ∀ x : ι → K, x ∈ X → u * x ∈ Y := spread_le_iff

theorem mem_times (h : u ∈ S) (m : x ∈ X) : u * x ∈ times S X := times_le.1 le_rfl u h x m

@[gcongr] theorem times_mono (h : S ⊆ S') (l : X ≤ Y) : times S X ≤ times S' Y := spread_mono h l

theorem le_times (h : 1 ∈ S) : X ≤ times S X := fun x m => by simpa using mem_times h m

theorem times_line_le : times S (line x) ≤ Y ↔ ∀ u ∈ S, u * x ∈ Y :=
  times_le.trans (forall₂_congr fun u _ => (line_le (X := (dg u).preimage Y)).trans Lin.Map.mem_preimage |>.symm.trans
    (forall₂_congr fun _ _ => Lin.Map.mem_preimage) |>.symm)

theorem times_times : times S (times S' X) ≤ times (S * S') X := times_le.2 fun u h x m =>
  Lin.Map.mem_preimage.1 <| (times_le (Y := (dg u).preimage _)).2 (fun v k y n => Lin.Map.mem_preimage.2 <| by
    rw [operator_coe_apply_eq, ← mul_assoc]; exact mem_times (Set.mul_mem_mul h k) n) m

theorem map_times (f : κ → ι) : (times S X).map (.pull f) = times ((· ∘ f) '' S) (X.map (.pull f)) := by
  rw [times, map_spread, times, spread_image]; rfl

theorem map_line (f : κ → ι) : (line x).map (.pull f) = line (x ∘ f) :=
  le_antisymm (Lin.Sub.map_le_iff.2 (line_le.2 (mem_comap.2 (by rw [Mat.pull_app]; exact self_mem_line)))) (line_le.2 ⟨x, self_mem_line, by simp; rfl⟩)

theorem on_line (h : ∀ i, Lies T (x i)) : On T (line x) :=
  Lies.of (y := line x) (lies_pi.2 h) fun g e => by rw [smul_line, e]

theorem on_times (h : ∀ u ∈ S, ∀ i, Lies T (u i)) (o : On T X) : On T (times S X) := on_spread (fun u m i => (toOp K).lies_iff.2 (h u m i)) o

theorem mem_pow_line {γ : K} : x ∈ (line fun _ : Unit => γ).pow ι ↔ ∀ i, γ ∣ x i :=
  Lin.Sub.mem_pow.trans (forall_congr' fun _ => mem_line.trans (exists_congr fun _ => ⟨fun h => (h ()).symm, fun h _ => h.symm⟩))

def Mixes (e : (Fin R → ℤ) →+* K) (X : Fin R → (lin K).Sub ι) (Y : (lin K).Sub ι) : Prop :=
  ∀ x : ι → K, x ∈ Y ↔ ∀ a, (fun i => e (Pi.single a 1) * x i) ∈ X a

variable {e : (Fin R → ℤ) →+* K}

omit [Finite ι] in
theorem sum_events (x : ι → K) : ∑ a, (fun i => e (Pi.single a 1) * x i) = x := funext fun i => by
  rw [Finset.sum_apply, ← Finset.sum_mul, ← map_sum, Finset.univ_sum_single (fun _ => 1)]; exact (congrArg (· * _) e.map_one).trans (one_mul _)

def mixed (e : (Fin R → ℤ) →+* K) : Subring ((Fin R → K) × K) where
  carrier := {z | ∀ a, e (Pi.single a 1) * z.2 = z.1 a * e (Pi.single a 1) ∧ e (Pi.single a 1) * z.1 a = z.2 * e (Pi.single a 1)}
  mul_mem' h k a := ⟨SemiconjBy.mul_right (h a).1 (k a).1, SemiconjBy.mul_right (h a).2 (k a).2⟩
  one_mem' := by simp
  add_mem' h k a := ⟨SemiconjBy.add_right (h a).1 (k a).1, SemiconjBy.add_right (h a).2 (k a).2⟩
  zero_mem' := by simp
  neg_mem' := by simp

theorem mixes_times {Φ : Type} {U : Set Φ} {v : Fin R → Φ → ι → K} {w : Φ → ι → K} {y : Fin R → ι → K}
    (h : ∀ t ∈ U, ∀ i, (fun a => v a t i * y a i, w t i * x i) ∈ mixed e) : Mixes e (fun a => times (v a '' U) (line (y a))) (times (w '' U) (line x)) := by
  refine fun z => ⟨fun m a => ?_, fun m => sum_events (e := e) z ▸ sum_mem fun a _ => ?_⟩
  · refine Lin.Map.mem_preimage.1 ((times_line_le (Y := (dg fun _ => e (Pi.single a 1)).preimage _)).2 (Set.forall_mem_image.2 fun t k => ?_) m)
    rw [Lin.Map.mem_preimage]
    convert mul_mem (mem_times (Set.mem_image_of_mem (v a) k) (self_mem_line (v := y a))) (e (Pi.single a 1)) using 1
    exact funext fun i => (h t k i a).1
  have := (times_line_le (Y := (dg fun _ => e (Pi.single a 1)).preimage (times (w '' U) (line x)))).2 (Set.forall_mem_image.2 fun t k => by
    rw [Lin.Map.mem_preimage]
    convert mul_mem (mem_times (Set.mem_image_of_mem w k) (self_mem_line (v := x))) (e (Pi.single a 1)) using 1
    exact funext fun i => (h t k i a).2) (m a)
  convert Lin.Map.mem_preimage.1 this using 1
  ext i; simp [← mul_assoc, ← map_mul, ← Pi.single_mul]

variable {c J : Type} [Fintype c]

def Pigeons (V : Set (c → K)) (J : Type) (R : ℕ) (η : ℝ) : Prop :=
  ∀ (γ : K) (P : Fin R → J → (lin K).Sub (Bool × c)) (S T : Set Site), S.Countable → T.Countable → (∀ u ∈ V, ∀ v, Lies T (u v)) →
    Lies Tᶜ γ → (∀ a j, On Tᶜ (P a j)) → (∀ a j, P a j ≤ (line fun _ : Unit => γ).pow _) →
    ∃ (e : Bool → (Fin R → ℤ) →+* K) (I : Bool → Finset (Fin R)) (φ : c → K), Disjoint (I true) (I false) ∧ (∀ b f, (∀ a ∈ I b, f a = 0) → e b f = 0) ∧
      (∀ b f, Lies (S ∪ T)ᶜ (e b f)) ∧ (∀ v, IsUnit (φ v) ∧ Lies Tᶜ (φ v)) ∧ ∀ j δ (Y : Bool → _), (∀ b, Mixes (e b) (P · j) (Y b)) →
        (∀ a, exc (times ((· ∘ Prod.snd) '' V) (P a j)) (P a j) ≤ δ) → dist (Y true) ((dg (φ ∘ Prod.snd)).preimage (Y false)) ≤ 4 * δ + η * (Fintype.card c * ‖γ‖)

theorem Pigeon.pigeons [Finite J] {Φ : Type} {p : Φ → c → Op (lin K)} {U : Set Φ} {η} (h : Pigeon p U (fun _ : J => Bool) R η) {V : Set (c → K)}
    (sub : ∀ f ∈ U, ∃ u ∈ V, p f = fun v => toOp K (u v)) : Pigeons V J R η := by
  classical
  intro γ P S T cS cT oV oγ oP le
  obtain ⟨A, cA, oA⟩ := Site.exists_large (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun j => eventually_on (P a j))
  obtain ⟨Q, φ, dis, on, unit, near⟩ := h _ P (A ∪ S) T (cA.union cS) cT
    (fun f m v => by obtain ⟨u, m, e⟩ := sub f m; rw [e]; exact (toOp K).lies_iff.2 (oV u m v)) (on_line fun _ => oγ) oP le
  choose e val zero mem using fun b => Grand.Transport.exists_op (Q b)
  obtain ⟨φ, rfl⟩ := (toOp_surjective (R := K)).comp_left φ
  have u v : IsUnit (φ v) := by simpa using (unit v).1.map (ofOp K)
  refine ⟨fun b => (ofOp K).toRingHom.comp (e b), fun b => {a | Q b a ≠ ⊥}, φ, Finset.disjoint_filter.2 fun a _ => by have := dis a; tauto,
    fun b f k => by simp [zero b f (by simpa using k)],
    fun b f => (ofOp K).lies_iff.2 (Op.lies_iff.2 (mem b f _ ((on b).subset (Set.compl_subset_compl.2 (Set.union_subset_union_left _ Set.subset_union_right))))),
    fun v => ⟨u v, (toOp K).lies_iff.1 (unit v).2⟩, fun j δ Y mix small => ?_⟩
  have eq b : Y b = (Q b).mix (P · j) := by
    ext x
    obtain ⟨y, m, rfl⟩ := (Q b).exists_sum x
    rw [mix b, (Q b).sum_mem_mix m]
    refine forall_congr' fun a => iff_of_eq (congrArg _ (funext fun i => ?_))
    have k a' : ofOp K (e b (Pi.single a 1)) * y a' i = (Pi.single a 1 : Fin R → ℤ) a' • y a' i := by
      rw [← toOp_apply, toOp_ofOp]; exact val b _ a' _ (Lin.Sub.mem_pow.1 (m a') i)
    change ofOp K (e b (Pi.single a 1)) * _ = _
    simp [Finset.mul_sum, k, Pi.single_apply]
  refine le_trans ?_ ((near j δ fun a => le_trans (excess_mono₃ (spread_le_iff.2 fun f m x k => by
    obtain ⟨u, m, e⟩ := sub f m; rw [e]; exact mem_times (Set.mem_image_of_mem (· ∘ Prod.snd) m) k) le_rfl) (small a)).trans (by simp))
  rw [← eq, ← eq]
  refine le_trans (le_of_eq (congrArg (dist · _) ?_)) ((dg (φ ∘ Prod.snd)).dist_preimage_le ((dg (φ ∘ Prod.snd)).image (Y true)) _)
  have : IsUnit (φ ∘ (Prod.snd : Bool × c → c)) := Pi.isUnit_iff.2 fun v => u v.2
  ext x; simp [this.mul_right_inj]

end FormsAsCovers.Rate.Match
