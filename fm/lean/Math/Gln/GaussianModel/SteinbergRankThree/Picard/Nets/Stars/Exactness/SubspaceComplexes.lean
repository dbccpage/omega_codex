import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Subspaces
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Koszul

noncomputable section

namespace SteinbergRankThree.Picard.Stars

open GaussianFoundations Lin.Sub Filter Topology Finset

variable {L : Lin}

section
variable {κ V : Type} [Finite κ] (d : L.Map κ κ)

def IsExact (X : L.Sub κ) : Prop := X ⊓ d.ker = d.image X

variable {d} {d' : L.Map κ κ} {X Y : L.Sub κ}

theorem isExact_iff : IsExact d X ↔ ∀ x, x ∈ X ∧ d x = 0 ↔ ∃ y ∈ X, d y = x := by simp [IsExact, SetLike.ext_iff]

namespace IsExact

theorem mem (h : IsExact d X) {x} (m : x ∈ X) : d x ∈ X ∧ d (d x) = 0 := (isExact_iff.1 h _).2 ⟨x, m, rfl⟩

theorem congr (h : IsExact d X) (e : ∀ x ∈ X, d x = d' x) : IsExact d' X := by rw [isExact_iff] at *; grind

theorem quot (h : IsExact d X) (k : IsExact d (X ⊓ Y)) {x} (m : x ∈ X) (n : d x ∈ Y) : ∃ y ∈ X, x - d y ∈ Y := by
  obtain ⟨z, ⟨a, b⟩, e⟩ := (isExact_iff.1 k (d x)).1 ⟨⟨(h.mem m).1, n⟩, (h.mem m).2⟩
  obtain ⟨y, c, e⟩ := (isExact_iff.1 h (x - z)).1 ⟨sub_mem m a, by simp [e]⟩
  exact ⟨y, c, by simpa [e] using b⟩

theorem sup (h : IsExact d X) (k : IsExact d Y) (i : IsExact d (X ⊓ Y)) : IsExact d (X ⊔ Y) := by
  refine isExact_iff.2 fun z => ⟨fun ⟨m, e⟩ => ?_, fun ⟨_, m, e⟩ => ?_⟩ <;> obtain ⟨x, a, y, b, rfl⟩ := mem_sup.1 m
  · obtain ⟨u, c, n⟩ := h.quot i a (eq_neg_of_add_eq_zero_left (map_add d .. ▸ e) ▸ neg_mem (k.mem b).1)
    obtain ⟨v, n, e⟩ := (isExact_iff.1 k _).1 ⟨add_mem n b, by simpa [(h.mem c).2] using e⟩
    exact ⟨_, mem_sup.2 ⟨u, c, v, n, rfl⟩, by rw [map_add, e]; abel⟩
  · exact e ▸ ⟨mem_sup.2 ⟨_, (h.mem a).1, _, (k.mem b).1, by simp⟩, by simp [(h.mem a).2, (k.mem b).2]⟩

theorem finsetSup {D : V → L.Sub κ} (h : ∀ B : Finset V, IsExact d (X ⊓ B.inf D))
    (e : ∀ A B : Finset V, X ⊓ B.inf D ⊓ A.sup D = A.sup (X ⊓ B.inf D ⊓ D ·)) (A B : Finset V) : IsExact d (X ⊓ B.inf D ⊓ A.sup D) := by
  classical
  induction A using Finset.induction generalizing B with
  | empty => simp [IsExact]
  | insert a A _ ih =>
    rw [e, sup_insert, ← e]
    apply sup _ (ih B)
    · convert ih (insert a B) using 1; rw [inf_insert]; ac_rfl
    · convert h (insert a B) using 1; rw [inf_insert]; ac_rfl

end IsExact

theorem isClosed_isExact [Ranked L] (d : L.Map κ κ) : IsClosed {X | IsExact d X} := isClosed_eq (by fun_prop) d.continuous_image

end

variable {h : ℕ} (t : ℕ → Fin h → L.Map Unit Unit)

def diff : L.Map (Finset (Fin h)) (Finset (Fin h)) := (Lin.Map.ofMat (.pull (·, ()))).comp <| .tuple fun I : Finset (Fin h) =>
  ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • (t #(I.erase c) c).comp (.ofMat (.pull fun _ => I.erase c))

theorem diff_apply (x I) : diff t x I = ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • t #(I.erase c) c (fun _ => x (I.erase c)) () := by
  simp [diff, -zsmul_eq_mul]

variable (h) in
def chains : BoundedLatticeHom (ℕ → L.Sub Unit) (L.Sub (Finset (Fin h))) where
  toFun N := inter fun I : Finset (Fin h) => (N #I).comap (.pull fun _ => I)
  map_inf' _ _ := by ext; simp [forall_and]
  map_top' := by ext; simp
  map_bot' := by ext; simp [funext_iff]
  map_sup' N N' := by
    ext x; simp only [Lin.Sub.mem_inter, Lin.Sub.mem_comap, Pi.sup_apply, Lin.Sub.mem_sup]
    refine ⟨fun h => ?_, fun ⟨a, m, b, n, e⟩ I => ⟨_, m I, _, n I, by rw [← e, _root_.map_add]⟩⟩
    choose a m b n e using h
    exact ⟨(a · ()), by simpa using m, (b · ()), by simpa using n, funext fun I => by simpa using congrFun (e I) ()⟩

def Acyclic (N : ℕ → L.Sub Unit) : Prop := IsExact (diff t) (chains h N)

variable {t} {t' : ℕ → Fin h → L.Map Unit Unit} {N N' : ℕ → L.Sub Unit}

@[simp] theorem mem_chains {x} : x ∈ chains h N ↔ ∀ I, (fun _ => x I) ∈ N #I := mem_inter.trans (by simp)

theorem card_le (I : Finset (Fin h)) : #I ≤ h := by simpa using I.card_le_univ

theorem card_erase_lt {I : Finset (Fin h)} {c} (m : c ∈ I) : #(I.erase c) < h := (card_erase_lt_of_mem m).trans_le (card_le I)

theorem chains_congr (e : ∀ a ≤ h, N a = N' a) : chains h N = chains h N' := by ext; simp [e, card_le]

namespace Acyclic

theorem congr (k : Acyclic t N) (e : ∀ a ≤ h, N a = N' a) (o : ∀ a < h, ∀ c, ∀ x ∈ N a, t a c x = t' a c x) : Acyclic t' N' := by
  rw [Acyclic, ← chains_congr e]
  exact IsExact.congr k fun x m => funext fun I => by
    simp only [diff_apply]; exact sum_congr rfl fun c n => by rw [o _ (card_erase_lt n) _ _ (mem_chains.1 m _)]

theorem of_tendsto [Ranked L] {X : ℕ → ℕ → L.Sub Unit} (k : ∀ n, Acyclic t (X n)) (l : ∀ a ≤ h, Tendsto (X · a) atTop (𝓝 (N a))) : Acyclic t N := by
  have e (N : ℕ → L.Sub Unit) : chains h N = univ.inf fun I : Finset (Fin h) => (N #I).comap (.pull fun _ => I) := by ext; simp
  refine (isClosed_isExact (diff t)).mem_of_tendsto (x := chains h N) (f := fun n => chains h (X n)) (b := atTop) ?_ (.of_forall k)
  simp only [e]; exact .finset_inf_nhds_apply fun I _ => ((continuous_comap _).tendsto _).comp (l _ (card_le I))

theorem finsetSup {V : Type} {D : V → ℕ → L.Sub Unit} (k : ∀ B : Finset V, Acyclic t (N ⊓ B.inf D))
    (e : ∀ a ≤ h, ∀ A B : Finset V, N a ⊓ B.inf (D · a) ⊓ A.sup (D · a) = A.sup (N a ⊓ B.inf (D · a) ⊓ D · a)) (A : Finset V) : Acyclic t (N ⊓ A.sup D) := by
  simpa [Acyclic] using IsExact.finsetSup (d := diff t) (X := chains h N) (D := chains h ∘ D) (fun B => by simpa [Acyclic] using k B) (fun A B => by
    simpa [Function.comp_def] using chains_congr (h := h) (N := N ⊓ B.inf D ⊓ A.sup D) (N' := A.sup (N ⊓ B.inf D ⊓ D ·)) fun a l => by simpa using e a l A B) A ∅

end Acyclic

open Maass RankTwoForms Half Lam MeasureTheory

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem colSpan_pi (J : ℕ → Submodule (Bop K)ᵐᵒᵖ (Bop K)) : colSpan (.pi .univ fun I : Finset (Fin h) => J #I) = chains h fun a => opSpan (J a) := by
  have : (.pi .univ fun I : Finset (Fin h) => J #I) = univ.inf fun I : Finset (Fin h) =>
      ((J #I).map (LinearMap.pi fun _ : Unit => .id)).comap (.funLeft (Bop K)ᵐᵒᵖ (Bop K) fun _ => I) := by ext; simp [funext_iff]
  rw [this, apply_inf_eq_inf_comp colSpan colSpan_inf colSpan_top]
  ext; simp only [mem_finsetInf, mem_chains, mem_univ, true_imp_iff, Function.comp_apply]
  exact forall_congr' fun I => by rw [colSpan_comap (F := .ofMat (.pull fun _ => I)) fun _ => by ext; simp, ← opSpan_eq]; simp

theorem acyclic_sub {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H}
    {j : ℕ → Cocycle σ P Γ} (T : ∀ a, L.Source (j a)) {M : ℕ → L.Sub} {q : Fin h → L.End} (comm : ∀ c d, Commute (q c) (q d))
    (le : ∀ a, M a ≤ L.sections (j a)) (mem : ∀ a < h, ∀ c, ∀ s ∈ M a, q c s ∈ M (a + 1))
    (ex : ∀ f : Finset (Fin h) → L.Fun, (∀ I, f I ∈ M #I) → kos q f = 0 → ∃ g : Finset (Fin h) → L.Fun, (∀ I, g I ∈ M #I) ∧ kos q g = f) :
    Acyclic (fun a c => Bop.val ((T (a + 1)).code (q c (T a).sec))) fun a => (T a).sub (M a) := by
  let Φ : Module.End (Bop K)ᵐᵒᵖ (Finset (Fin h) → Bop K) := .pi fun I =>
    ∑ c ∈ I, (-1 : ℤ) ^ #(I.filter (· < c)) • (T (#(I.erase c) + 1)).code (q c (T #(I.erase c)).sec) • .proj (I.erase c)
  let C (f : Finset (Fin h) → L.Fun) (I : Finset (Fin h)) := (T #I).code (f I)
  have k {f : Finset (Fin h) → L.Fun} (m : ∀ I, f I ∈ M #I) (I) : kos q f I ∈ M #I :=
    kos_mem fun c n => card_erase_add_one n ▸ mem _ (card_erase_lt n) c _ (m _)
  have e {f : Finset (Fin h) → L.Fun} (m : ∀ I, f I ∈ M #I) : Φ (C f) = C (kos q f) := funext fun I => by
    simp only [Φ, C, kos, LinearMap.pi_apply, LinearMap.sum_apply, map_sum, map_zsmul]
    refine sum_congr rfl fun c n => ?_
    rw [(T _).code_map (T #I) (q c) (le _ (m _)), card_erase_add_one n]; rfl
  have o (x) : (x ∈ Submodule.pi .univ fun I : Finset (Fin h) => (M #I).map (T #I).code) ↔ ∃ f, (∀ I, f I ∈ M #I) ∧ C f = x := by
    simp [funext_iff, C, Classical.skolem, forall_and]
  have d (v) : column (Φ v) = (diff fun a c => Bop.val ((T (a + 1)).code (q c (T a).sec))).comp (column v) := by
    ext; simp [Φ, diff_apply, -zsmul_eq_mul]
  simp only [Acyclic, IsExact, (T _).sub_of_le (le _), ← colSpan_pi]
  rw [← colSpan_map d, Lin.Map.ker, ← colSpan_bot, ← colSpan_comap d, ← colSpan_inf]
  congr 1; ext x
  simp only [Submodule.mem_inf, Submodule.mem_map, o]
  constructor
  · rintro ⟨⟨f, m, rfl⟩, z⟩
    obtain ⟨g, n, rfl⟩ := ex f m (funext fun I => (T #I).code_injOn (le _ (k m I)) (zero_mem _) ((congrFun ((e m).symm.trans z) I).trans (map_zero _).symm))
    exact ⟨_, ⟨g, n, rfl⟩, e n⟩
  · rintro ⟨_, ⟨f, m, rfl⟩, rfl⟩
    exact ⟨⟨_, k m, (e m).symm⟩, show Φ _ = 0 by rw [e m, e (k m), kos_kos comm]; exact funext fun _ => map_zero _⟩

end SteinbergRankThree.Picard.Stars
