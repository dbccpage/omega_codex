import Gln.GaussianModel.Varieties.Jets.FreeComplex

noncomputable section
namespace GaussianVarieties.Jets
open Finset RamanujanBound RamanujanBound.Koszul Function
open scoped ENNReal

variable {σ Λ M N : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

section
variable [LinearOrder σ] {x y : σ → Module.End Λ M}

theorem kos_kos (h : ∀ i j, Commute (x i) (x j)) (c) : kos x (kos x c) = 0 := by
  ext T
  simp only [kos_apply, map_sum, map_zsmul, smul_sum, smul_smul]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun ⟨i, j⟩ m => ?_) (fun ⟨i, j⟩ m => ?_) (fun ⟨i, j⟩ m => ?_) fun _ _ => rfl
  all_goals obtain ⟨hi, n, hj⟩ : i ∈ T ∧ j ≠ i ∧ j ∈ T := by simpa using m
  · have e (m) : x j (x i m) = x i (x j m) := LinearMap.congr_fun (h j i) m
    dsimp only
    rw [sign_erase _ hi, sign_erase _ hj, erase_right_comm, e, ← add_smul]
    obtain l | l := n.lt_or_gt <;> simp [l, l.not_gt, mul_comm]
  · simp [n]
  · simp [hi, hj, n.symm]

theorem kos_add (c) : kos (x + y) c = kos x c + kos y c := by ext; simp [kos_apply, sum_add_distrib]

theorem kos_comp {y : σ → Module.End Λ N} {f : M →ₗ[Λ] N} (h : ∀ j m, f (x j m) = y j (f m)) (c) :
    f.compLeft _ (kos x c) = kos y (f.compLeft _ c) := by ext; simp [kos_apply, h]

theorem kos_insert {j : σ} {T : Finset σ} (h : ∀ i ∈ T, j < i) (c) : kos x c (insert j T) = x j (c T) - kos x (fun U => c (insert j U)) T := by
  have n : j ∉ T := fun m => (h j m).false
  rw [kos_apply, sum_insert n, erase_insert n, kos_apply, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · rw [sign, prod_eq_one, one_smul]; grind
  · exact sum_congr rfl fun i m => by rw [sign_insert _ n, ite_eq_left (h i m), erase_insert_of_ne (h i m).ne, neg_smul]

end

variable [BigLength Λ] {A B C A' B' : Submodule Λ M}

def gap (A B : Submodule Λ M) : ℝ≥0∞ := moduleLength Λ (A.map B.mkQ)

theorem moduleLength_map₂ (f : M →ₗ[Λ] N) (i : Injective f) : moduleLength Λ (A.map f) = moduleLength Λ A := (moduleLength_congr (A.equivMapOfInjective f i)).symm

theorem moduleLength_map_add (f : M →ₗ[Λ] N) : moduleLength Λ (A.map f) + moduleLength Λ ↥(A ⊓ f.ker) = moduleLength Λ A := by
  rw [moduleLength_eq_ker_add_range (f ∘ₗ A.subtype), LinearMap.range_comp, A.range_subtype, LinearMap.ker_comp, ← A.map_comap_subtype,
    moduleLength_map₂ _ A.injective_subtype, add_comm]

theorem gap_add : gap A B + moduleLength Λ ↥(A ⊓ B) = moduleLength Λ A := by rw [← moduleLength_map_add (A := A) B.mkQ, B.ker_mkQ, gap]

theorem gap_eq_zero (h : A ≤ B) : gap A B = 0 := by rw [gap, LinearMap.le_ker_iff_map.1 (h.trans B.ker_mkQ.ge)]; simp

theorem gap_comap (f : M →ₗ[Λ] N) (B) : gap A (.comap f B) = gap (A.map f) B := by
  rw [gap, ← moduleLength_map₂ ((B.comap f).mapQ B f le_rfl), ← A.map_comp, Submodule.mapQ_mkQ, A.map_comp, gap]
  exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ (by simp [LinearMap.ker_comp]))

theorem gap_mono (a : A ≤ A' ⊔ B) (b : B' ≤ B) : gap A B ≤ gap A' B' := by
  refine (moduleLength_mono ((Submodule.map_mono a).trans ?_)).trans (moduleLength_map_le (Submodule.factor b) _)
  simp [← A'.map_comp]

theorem gap_le (a : A ≤ A') (b : B' ≤ B) : gap A B ≤ gap A' B' := gap_mono (a.trans le_sup_left) b

theorem gap_inf : gap A (A ⊓ B) = gap A B := by
  have e (B) : gap A B = gap ⊤ (.comap A.subtype B) := by rw [gap_comap, A.map_subtype_top]
  rw [e, e, Submodule.comap_inf, A.comap_subtype_self, top_inf_eq]

theorem gap_trans (B) : gap A C ≤ gap A B + gap (A ⊓ B) C := by
  rw [gap, ← gap_add (B := (A ⊓ B).map C.mkQ), ← gap_comap, ← gap_inf (B := B)]
  exact add_le_add (gap_le le_rfl (Submodule.le_comap_map ..)) (moduleLength_mono inf_le_right)

theorem gap_pi {ι : Type} [Fintype ι] {A B : ι → Submodule Λ M} : gap (.pi .univ A) (.pi .univ B) ≤ ∑ i, gap (A i) (B i) := by
  have e : .pi .univ B = Submodule.comap (LinearMap.piMap fun i => (B i).mkQ) ⊥ := by ext; simp [funext_iff]
  rw [e, gap_comap]
  refine (moduleLength_map_le ..).trans <| (moduleLength_mono (B := (LinearMap.piMap fun i => ((A i).map (B i).mkQ).subtype).range) ?_).trans <|
    (moduleLength_range_le _).trans ((moduleLength_pi_le _).trans (by simp [gap]))
  exact Submodule.map_le_iff_le_comap.2 fun v h => ⟨fun i => ⟨_, v i, h i trivial, rfl⟩, rfl⟩

def hom (d : Module.End Λ M) (A : Submodule Λ M) : ℝ≥0∞ := gap (A ⊓ d.ker) (A.map d)

theorem realLength_nonneg : 0 ≤ rlen Λ M := ENNReal.toReal_nonneg

theorem gap_eq (f : M →ₗ[Λ] N) (fin : moduleLength Λ A ≠ ⊤) (h : B ≤ A ⊓ f.ker) :
    gap (A ⊓ f.ker) B ≠ ⊤ ∧ (gap (A ⊓ f.ker) B).toReal = rlen Λ A - rlen Λ (A.map f) - rlen Λ B := by
  have e := moduleLength_map_add (A := A) f
  rw [← gap_add (A := A ⊓ f.ker) (B := B), inf_eq_right.2 h] at e
  simp only [← e, ENNReal.add_ne_top] at fin
  simp [rlen, ← e, ENNReal.toReal_add, fin]

theorem hom_le {d : Module.End Λ M} {d' : Module.End Λ N} {f : M →ₗ[Λ] N} (dd : ∀ m, d (d m) = 0) (h : ∀ m, f (d m) = d' (f m)) (mem : ∀ m ∈ A, d m ∈ A) :
    hom d A ≤ hom d' (A.map f) + hom d (A ⊓ f.ker) ∧ hom d (A ⊓ f.ker) ≤ hom d A + hom d' (A.map f) ∧
      hom d' (A.map f) ≤ hom d (A ⊓ f.ker) + hom d A := by
  let W := A ⊓ d'.ker.comap f
  let B := ((A.map f).map d').comap f
  have w : hom d' (A.map f) = gap W B := by rw [gap_comap, ← Submodule.map_inf_eq_map_inf_comap, hom]
  have z : A ⊓ d.ker ≤ W := fun m ⟨a, (b : _ = _)⟩ => ⟨a, by simp [← h, b]⟩
  rw [w]
  refine ⟨(gap_trans B).trans (add_le_add (gap_le z le_rfl) (gap_mono ?_ (Submodule.map_mono inf_le_left))),
    (gap_trans (A.map d)).trans (add_le_add (gap_le (inf_le_inf_right _ inf_le_left) le_rfl) ?_),
    (gap_trans (((A ⊓ f.ker).map d).comap d)).trans (add_le_add ?_ (gap_mono ?_ ?_))⟩
  · rintro m ⟨⟨a, b : _ = _⟩, _, ⟨n, hn, rfl⟩, e⟩
    exact Submodule.mem_sup.2 ⟨m - d n, ⟨⟨sub_mem a (mem n hn), by simp [h, e]⟩, by simp [b, dd]⟩, _, ⟨n, hn, rfl⟩, by simp⟩
  · refine (gap_le (A' := W.map d) ?_ le_rfl).trans ?_
    · rintro _ ⟨⟨⟨-, b : _ = _⟩, -⟩, n, hn, rfl⟩
      exact ⟨n, ⟨hn, by simp [← h, b]⟩, rfl⟩
    rw [← gap_comap, ← gap_inf (B := B)]
    refine gap_le le_rfl ?_
    rintro m ⟨⟨a, -⟩, _, ⟨n, hn, rfl⟩, e⟩
    exact ⟨m - d n, ⟨sub_mem a (mem n hn), by simp [h, e]⟩, by simp [dd]⟩
  · rw [gap_comap]
    refine gap_le ?_ le_rfl
    rintro _ ⟨m, ⟨a, b⟩, rfl⟩
    exact ⟨⟨mem m a, (h m).trans b⟩, dd m⟩
  · rintro m ⟨⟨a, -⟩, n, ⟨b, c : _ = _⟩, e⟩
    exact Submodule.mem_sup.2 ⟨m - n, ⟨sub_mem a b, by simp [e]⟩, n, ⟨0, zero_mem _, by simp [c]⟩, by simp⟩
  · rintro _ ⟨m, a, rfl⟩
    exact ⟨_, ⟨m, a, rfl⟩, (h m).symm⟩

abbrev strand {G : Type} [AddCommGroup G] (deg : G → Submodule Λ M) (w : σ → G) (g : G) : Submodule Λ (Finset σ → M) :=
  .pi .univ fun T => deg (g + ∑ j ∈ T, w j)

theorem hom_mul [LinearOrder σ] {G : Type} [AddCommGroup G] (deg : G → Submodule Λ M) {z : σ → Module.End Λ M} {p q : Module.End Λ M} {a b : G}
    (zz : ∀ i j, Commute (z i) (z j)) (pz : ∀ i, Commute p (z i)) (qz : ∀ i, Commute q (z i)) (pq : Commute p q)
    (hp : ∀ g, ∀ m ∈ deg g, p m ∈ deg (g + a)) (hq : ∀ g, ∀ m ∈ deg g, q m ∈ deg (g + b)) (e : σ → G) (j g) :
    hom (kos (update z j (p * q))) (strand deg (update e j (a + b)) g) ≤
      hom (kos (update z j q)) (strand deg (update e j b) (g + a)) + hom (kos (update z j p)) (strand deg (update e j a) g) := by
  let ε := kos (Pi.single j (1 : Module.End Λ M))
  let y := update z j 0
  let κ := kos y
  let π : Module.End Λ (Finset σ → M) := .pi fun T => if j ∈ T then 0 else .proj T
  let x (p : Module.End Λ M) : Module.End Λ (Finset σ → M) := p.compLeft _
  have hε (c T) : ε c T = if j ∈ T then sign j T • c (T.erase j) else 0 := by simp [ε, kos_apply, Pi.single_apply, DFunLike.ite_apply]
  have hπ (c T) : π c T = if j ∈ T then 0 else c T := by simp [π, DFunLike.ite_apply]
  have hx (p c T) : x p c T = p (c T) := rfl
  have K (p c) : kos (update z j p) c = κ c + x p (ε c) := by
    have : update z j p = y + Pi.single j p := by funext i; by_cases h : i = j <;> simp [h, y]
    rw [this, kos_add]
    ext; simp [κ, hx, hε, kos_apply, Pi.single_apply, DFunLike.ite_apply, apply_ite p]
  have yy (i l) : Commute (y i) (y l) := by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, zz]
  have εε (c) : ε (ε c) = 0 := by ext; simp [hε]
  have εκ (c) : ε (κ c) = -κ (ε c) := by
    have := kos_kos (x := y + Pi.single j 1) (fun i l => by by_cases h : i = j <;> by_cases k : l = j <;> simp [y, h, k, zz]) c
    simp only [kos_add, map_add, kos_kos yy] at this
    rw [εε] at this
    exact eq_neg_of_add_eq_zero_left (by simpa using this)
  have κx {p} (h : ∀ i, Commute p (z i)) (c) : κ (x p c) = x p (κ c) :=
    (kos_comp (fun i => LinearMap.congr_fun (show Commute p (y i) by by_cases k : i = j <;> simp [y, h, k])) c).symm
  have εx (a c) : ε (x a c) = x a (ε c) := by ext T; by_cases h : j ∈ T <;> simp [hε, hx, h]
  have πx (a c) : π (x a c) = x a (π c) := by ext T; by_cases h : j ∈ T <;> simp [hπ, hx, h]
  have ππ (c) : π (π c) = π c := by ext T; by_cases h : j ∈ T <;> simp [hπ, h]
  have πε (c) : π (ε c) = 0 := by ext T; by_cases h : j ∈ T <;> simp [hπ, hε, h]
  have επ (c) : ε (π c) = ε c := by ext T; simp [hπ, hε]
  have κπ (c) : κ (π c) = π (κ c) := by
    ext T
    simp only [κ, hπ, kos_apply]
    split
    · exact sum_eq_zero fun i _ => by by_cases h : j = i <;> simp [y, *]
    · simp [*]
  have xx (c) : x (p * q) c = x p (x q c) ∧ x (p * q) c = x q (x p c) := ⟨rfl, pq.eq ▸ rfl⟩
  have S (a) (T : Finset σ) : ∑ i ∈ T, update e j a i = (if j ∈ T then a else 0) + ∑ i ∈ T.erase j, e i := by
    rw [← sum_congr rfl fun i (m : i ∈ T.erase j) => update_of_ne (ne_of_mem_erase m) a e]
    split <;> simp [*]
  have mem (a g c) : c ∈ strand deg (update e j a) g ↔ ∀ T, c T ∈ deg (g + (if j ∈ T then a else 0) + ∑ i ∈ T.erase j, e i) := by
    simp only [Submodule.mem_pi, S, add_assoc, Set.mem_univ, true_imp_iff]
  clear_value ε κ π x
  let α := π + x q * (1 - π)
  let β := x p * π + (1 - π)
  refine (gap_trans (((strand deg (update e j b) (g + a)).map (kos (update z j q))).comap β)).trans (add_le_add ?_ ?_)
  · rw [gap_comap]
    refine gap_le ?_ le_rfl
    rintro _ ⟨c, ⟨m, z : _ = _⟩, rfl⟩
    refine ⟨(mem ..).2 fun T => ?_, Eq.trans ?_ ((congrArg β z).trans (map_zero _))⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · simpa [β, hx, hπ, h, add_assoc] using this
      · simpa [β, hx, hπ, h, add_right_comm g a] using hp _ _ this
    · simp [β, K, κx pz, εx, πx, πε, επ, κπ, (xx _).1]
      rw [← (xx _).1, ← (xx _).2]; abel
  · refine (gap_mono (A' := (strand deg (update e j a) g ⊓ (kos (update z j p)).ker).map α) ?_ le_rfl).trans ?_
    · rintro c ⟨⟨m, z : _ = _⟩, w, n, r⟩
      replace m := (mem ..).1 m
      replace n := (mem ..).1 n
      have z' : π (κ c) = 0 := by simpa [K, πx, πε] using congrArg π z
      have q₁ : π (κ w) = x p (π c) := by simpa [K, β, πx, πε, ππ] using congrArg π r
      have q₂ : -κ (ε w) = x p (ε c) := by simpa [επ, εκ, εx] using congrArg ε q₁
      refine Submodule.mem_sup.2 ⟨_, ⟨π c + ε w, ⟨(mem ..).2 fun T => ?_, ?_⟩, rfl⟩, _, ⟨w - π w, (mem ..).2 fun T => ?_, rfl⟩, ?_⟩
      · by_cases h : j ∈ T
        · simpa [hπ, hε, h] using zsmul_mem (n (T.erase j)) (sign j T)
        · simpa [hπ, hε, h] using m T
      · simp [K, κπ, z', επ, εε, ← q₂]
      · by_cases h : j ∈ T
        · simpa [hπ, h, add_assoc] using n T
        · simp [hπ, h]
      · simp [K, β] at r
        simp [α, K, ππ, πε, κπ, επ, q₁]
        linear_combination (norm := abel) r
    rw [← gap_comap]
    refine gap_le le_rfl ?_
    rintro _ ⟨c, m, rfl⟩
    refine ⟨α c, (mem ..).2 fun T => ?_, ?_⟩
    · have := (mem ..).1 m T
      by_cases h : j ∈ T
      · rw [show α c T = q (c T) by simp [α, hx, hπ, h]]
        exact (congrArg deg (by simp only [h, ite_true]; abel)).le (hq _ _ this)
      · simpa [α, hx, hπ, h] using this
    · simp [α, K, κx qz, εx, πx, πε, επ, κπ, (xx _).2]
      abel

namespace Axial
variable [LinearOrder σ] (P : Axial σ Λ M)

omit [BigLength Λ] [LinearOrder σ] in
theorem pow_mem (j) (c : ℕ) {g g' m} (h : m ∈ P.deg g) (e : g + c = g') : (P.axis j ^ c) m ∈ P.deg g' := by
  subst e
  induction c with
  | zero => simpa
  | succ c k => simpa [pow_succ', add_assoc] using P.axis_mem j k

def chainsOf (e : σ → ℕ) (g : ℤ) : Submodule Λ (Finset σ → M) := .pi .univ fun T => P.deg (g + ∑ j ∈ T, (e j : ℤ))

abbrev kosOf (e : σ → ℕ) := kos fun j => P.axis j ^ e j

def homOf (e : σ → ℕ) (g : ℤ) : ℝ≥0∞ := hom (P.kosOf e) (P.chainsOf e g)

omit [BigLength Λ] in
theorem kosOf_kosOf (e c) : P.kosOf e (P.kosOf e c) = 0 := kos_kos (fun i j => (P.comm i j).pow_pow ..) c

omit [BigLength Λ] in
theorem kosOf_mem {e g c} (h : c ∈ P.chainsOf e g) : P.kosOf e c ∈ P.chainsOf e g := fun T _ => by
  rw [kos_apply]
  exact Submodule.sum_mem _ fun j m => zsmul_mem (P.pow_mem j _ (h _ trivial) (by rw [add_assoc, sum_erase_add _ _ m])) _

theorem homOf_add (e : σ → ℕ) (j) (a b : ℕ) (g) :
    P.homOf (update e j (a + b)) g ≤ P.homOf (update e j b) (g + a) + P.homOf (update e j a) g := by
  have x (a) : (fun i => P.axis i ^ update e j a i) = update (fun i => P.axis i ^ e i) j (P.axis j ^ a) := funext (apply_update (P.axis · ^ ·) e j a)
  have w (a : ℕ) (i) : ((update e j a i : ℕ) : ℤ) = update (fun i => (e i : ℤ)) j a i := apply_update (fun _ (n : ℕ) => (n : ℤ)) e j a i
  simp only [homOf, kosOf, chainsOf, x, w, pow_add, Nat.cast_add]
  exact hom_mul P.deg (fun _ _ => (P.comm ..).pow_pow ..) (fun _ => (P.comm ..).pow_pow ..) (fun _ => (P.comm ..).pow_pow ..) ((P.comm ..).pow_pow ..)
    (fun _ _ h => P.pow_mem j a h rfl) (fun _ _ h => P.pow_mem j b h rfl) ..

end Axial
end GaussianVarieties.Jets
