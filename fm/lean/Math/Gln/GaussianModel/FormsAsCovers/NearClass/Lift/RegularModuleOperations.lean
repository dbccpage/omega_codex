import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Complex
import Gln.GaussianModel.AllRanks.Variety.AmbientSpace

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound Grand GaussianFoundations.Laurent QuaternionForms Submodule CategoryTheory
open Grand.Lift (Seen moduleProduct vec vec_mem moduleProduct_le_iff moduleProduct_span_le_iff Carrier Stable rowOn)
open GaussianFoundations.TestsBoundedBy (odd)
open Grand.Variety (ev)
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K R V : Type} [OpField K] [Ring R] [AddCommGroup V] [Module R V] {σ : A →+* K} {S O : Set Site}

variable (K) in
theorem exists_units (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] :
    ∃ E : α → α → K, (∀ S T U V, E S T * E U V = if T = U then E S V else 0) ∧ ∑ T, E T T = 1 := by
  obtain ⟨u, Q, -, -, full, -⟩ := Mx.exists_full K α (0 : K)
  refine ⟨fun S T => Q.inj S * Q.proj T, fun S T U V => ?_, full⟩
  rw [mul_assoc, ← mul_assoc (Q.proj T), Q.proj_mul_inj]
  split <;> simp

variable (𝔸) in
def folds (m : K →+* A) {f : B →+* A} (comm : ∀ a i, Commute (m a) (f (𝔸.x i))) : Folds 𝔸 f :=
  have h := exists_units K (Finset (Fin (r + 1)))
  ⟨fun S T => m (h.choose S T), fun _ _ _ _ => by rw [← map_mul, h.choose_spec.1, apply_ite m, map_zero], by rw [← map_sum, h.choose_spec.2, map_one], fun _ _ => comm _⟩

variable (𝔸) in
theorem exists_folds (m : K →+* A) {f : B →+* A} (comm : ∀ a i, Commute (m a) (f (𝔸.x i))) : ∃ Q : Folds 𝔸 f, ∀ S T, Q.E S T ∈ m.range :=
  ⟨folds 𝔸 m comm, fun _ _ => ⟨_, rfl⟩⟩

abbrev each (x : K) : Module.End Kᵐᵒᵖ (ℕ → K) := DistribSMul.toLinearMap Kᵐᵒᵖ _ x

def diag (φ : K →+* Module.End R V) : K →+* Module.End R (ℕ → V) :=
  .mk' ⟨⟨fun a => (φ a).compLeft ℕ, by ext; simp⟩, fun _ _ => by ext; simp⟩ fun _ _ => by ext; simp

variable {φ φ' : K →+* Module.End R V} {X Y : Submodule Kᵐᵒᵖ (ℕ → K)} {x : K}

@[simp] theorem diag_apply (a y i) : diag φ a y i = φ a (y i) := rfl

theorem diag_vec (ξ : ℕ → K) (v) : diag φ x (vec φ ξ v) = vec φ (x • ξ) v := by ext; simp

theorem tensor_map_each : moduleProduct φ (X.map (each x)) = (moduleProduct φ X).map (diag φ x) :=
  le_antisymm (moduleProduct_le_iff.2 fun _ ⟨_, m, e⟩ v => ⟨_, vec_mem m v, e ▸ diag_vec ..⟩)
    (map_le_iff_le_comap.2 (moduleProduct_le_iff.2 fun ξ m v => mem_comap.2 (diag_vec ξ v (φ := φ) ▸ vec_mem (mem_map_of_mem (f := each x) m) v)))

theorem diag_mem (h : ∀ ξ ∈ X, x • ξ ∈ Y) {y} (m : y ∈ moduleProduct φ X) : diag φ x y ∈ moduleProduct φ Y :=
  (Grand.Lift.gc_moduleProduct φ).monotone_l (map_le_iff_le_comap (f := each x).2 h) ((tensor_map_each (φ := φ) (x := x)).ge (mem_map_of_mem m))

theorem mem_tensor_inf_ker {F F'} (fg : X.FG) (h : Seen X F) (k : Seen Y F') (l : ∀ ξ ∈ X, x • ξ ∈ Y) {y} (m : y ∈ moduleProduct φ X) (z : diag φ x y = 0) :
    y ∈ moduleProduct φ (X ⊓ (each x).ker) :=
  (Grand.Lift.gc_moduleProduct φ).monotone_l (show X ⊓ (LinearMap.funLeft Kᵐᵒᵖ K (Subtype.val : F' → _) ∘ₗ each x).ker ≤ X ⊓ (each x).ker from
      fun ξ m => ⟨m.1, k _ (l ξ m.1) fun i n => congrFun m.2 ⟨i, n⟩⟩)
    (h.mem_moduleProduct_inf_ker fg _ (.funLeft R V (Subtype.val : F' → _) ∘ₗ diag φ x) (fun _ _ => by ext; simp) m (by simp [z]))

theorem tensor_short_exact {F F' Z} (fg : X.FG) (h : Seen X F) (h' : Seen Y F') (k : Z = X ⊓ (each x).ker ∧ Y = X.map (each x)) :
    moduleProduct φ Z = moduleProduct φ X ⊓ (diag φ x).ker ∧ moduleProduct φ Y = (moduleProduct φ X).map (diag φ x) := by
  obtain ⟨rfl, rfl⟩ := k
  refine ⟨le_antisymm (moduleProduct_le_iff.2 fun ξ m v => ⟨vec_mem m.1 v, ?_⟩) fun y m => mem_tensor_inf_ker fg h h' (fun _ => mem_map_of_mem (f := each x)) m.1 m.2, tensor_map_each⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, diag_vec, show x • ξ = 0 from m.2]; ext; simp

namespace Source
variable (N : Source 𝔽 σ S)

theorem fg (g) : (N.sec g).FG := (N.generators g).imp fun _ => And.left

theorem smul_mem (g) (l : Lies Sᶜ x) : ∀ ξ ∈ N.sec g, x • ξ ∈ N.sec g := by
  obtain ⟨s, e, o⟩ := N.generators g
  rw [← e]
  refine span_le (p := .comap (each x) (span Kᵐᵒᵖ (s : Set (ℕ → K)))).2 fun ξ m => mem_comap.2 ?_
  convert Submodule.smul_mem (span Kᵐᵒᵖ (s : Set (ℕ → K))) (.op x) (subset_span m) using 1
  exact funext fun i => (l.apart (o ξ m i) disjoint_compl_left).commute

theorem step (g) (k : ℕ) (i) : ∀ ξ ∈ N.sec (g + k • 𝔽.h), σ.comp 𝔽.val (𝔸.x i) • ξ ∈ N.sec (g + (k + 1) • 𝔽.h) :=
  fun _ => N.act_mem (by simpa [add_smul] using 𝔸.mem i)

abbrev twist (a : 𝔽.nef) : Source 𝔽 σ S where
  sec g := N.sec (g + a)
  act_mem m := N.act_mem (by simpa using m)
  exact g := by simpa only [add_right_comm] using N.exact (g + a)
  chi := .shift a.1 N.chi
  generators _ := N.generators _
  rank _ := N.rank _
  seen _ := N.seen _

abbrev mono (l : S ⊆ O) : Source 𝔽 σ O := { N with generators g := (N.generators g).imp fun _ h => ⟨h.1, fun ξ m i => (h.2 ξ m i).mono l⟩ }

variable (𝔽 σ S) in
abbrev zero : Source 𝔽 σ S where
  sec _ := ⊥
  act_mem := by simp +contextual
  exact _ _ m _ := ⟨0, fun _ => rfl, (map_zero _).trans (funext m).symm⟩
  chi := 0
  generators _ := ⟨∅, by simp⟩
  rank := by simp
  seen _ := ⟨∅, fun _ m _ => m⟩

theorem generators_map (l : S ⊆ O) (o : Lies O x) (g) : ∃ s : Finset (ℕ → K), span Kᵐᵒᵖ s = (N.sec g).map (each x) ∧ ∀ ξ ∈ s, ∀ i, Lies O (ξ i) := by
  classical
  obtain ⟨s, e, h⟩ := N.generators g
  exact ⟨s.image (each x), by rw [Finset.coe_image, span_image, e], Finset.forall_mem_image.2 fun ξ n i => lies_mul o ((h ξ n i).mono l)⟩

abbrev scale {m : K →+* K} {u : K} (o' : ∀ a, Lies Sᶜ (m a)) (o : Lies O (m u)) (l : S ⊆ O) (i : m u * m u = m u) (c : ∀ a, Commute (m u) (σ a)) :
    Source 𝔽 σ O where
  sec g := (N.sec g).map (each (m u))
  act_mem a := by rintro ⟨ξ, n, rfl⟩; exact ⟨_, N.act_mem a n, funext fun _ => (c _).left_comm _⟩
  exact g v n z := by
    choose a n e using n
    obtain rfl := funext e
    obtain ⟨b, k, e⟩ := N.exact g _ (fun T => N.smul_mem _ (o' u) _ (n T)) z
    exact ⟨(m u • b ·), fun T => ⟨_, k T, rfl⟩, funext fun T => by rw [kos_smul (f := σ.comp 𝔽.val) fun _ => c _, e, smul_smul, i]; rfl⟩
  chi := ‖u‖ • N.chi
  generators := N.generators_map l o
  rank g := by
    rw [show Rk ((N.sec g).map (each (m u))) ⊥ = _ from
      Grand.Lift.gauge_map Rk (Rk_ne_top (N.fg g) ⊥) ((Module.toModuleEnd Kᵐᵒᵖ (ℕ → K)).comp m) (fun a => N.smul_mem g (o' a)) u]
    simp [N.rank]
  seen g := (N.seen g).imp fun _ h => h.mono (map_le_iff_le_comap.2 (N.smul_mem g (o' u)))

abbrev image (Z W : Source 𝔽 σ S) (o : Lies S x) (c : ∀ a, Commute x (σ (𝔽.val a))) (ker : ∀ g, Z.sec g = N.sec g ⊓ (each x).ker)
    (l : ∀ g, ∀ ξ ∈ N.sec g, x • ξ ∈ W.sec g) : Source 𝔽 σ S where
  sec g := (N.sec g).map (each x)
  act_mem a := by rintro ⟨ξ, n, rfl⟩; exact ⟨_, N.act_mem a n, funext fun _ => (c _).left_comm _⟩
  exact g := Acyclic.image (V := fun k => N.sec (g + k • 𝔽.h)) (fun _ => c _) (N.step g) (N.exact g) (by have := Z.exact g; simp only [ker] at this; exact this)
  chi := N.chi - Z.chi
  generators := N.generators_map le_rfl o
  rank g := by
    have := congrArg ENNReal.toReal (Rk.map_add_ker (each x) (N.sec g))
    rw [← ker, ENNReal.toReal_add (Rk_ne_top ((N.fg g).map _) _) (Rk_ne_top (Z.fg g) _), Z.rank, N.rank] at this
    exact eq_sub_of_add_eq this
  seen g := (W.seen g).imp fun _ h => h.mono (map_le_iff_le_comap.2 (l g))

theorem tensor_sec_congr (h : ∀ x, Lies S x → φ' x = φ x) (g) : moduleProduct φ' (N.sec g) = moduleProduct φ (N.sec g) := by
  obtain ⟨s, e, o⟩ := N.generators g
  have {ξ} (m : ξ ∈ s) : vec φ' ξ = vec φ ξ := by ext; simp [h _ (o ξ m _)]
  exact eq_of_forall_ge_iff fun Y => by simp +contextual [← e, moduleProduct_span_le_iff, this]

variable {F : Finset ℕ} {π : ℕ → K}

theorem rowOn_inj {g} (h : ∀ ξ ∈ N.sec g, ∑ i ∈ F, π i * ξ i = 0 → ξ = 0) (y) (m : y ∈ moduleProduct φ (N.sec g)) (z : rowOn φ F π y = 0) : y = 0 := by
  obtain ⟨_, s⟩ := N.seen g
  refine (moduleProduct_le_iff (Y := ⊥)).2 (fun ξ m v => ?_)
    (s.mem_moduleProduct_inf_ker (N.fg g) (.pi fun _ : Unit => ∑ i ∈ F, π i • .proj i) (.pi fun _ => rowOn φ F π) (fun _ _ => by ext; simp [rowOn]) m (funext fun _ => z))
  obtain rfl := h ξ m.1 (by simpa using congrFun m.2 ())
  exact funext fun _ => by simp

end Source

variable [BigLength R] (𝕍 : Ambient 𝔽 K) (N : Source 𝔽 𝕍.σ (.range odd)) (M : Carrier K R)

theorem Source.acyclic_ten_sec (g) : Acyclic 𝔸 (((diag φ).comp 𝕍.σ).comp 𝔽.val) fun k => (moduleProduct φ (N.sec (g + k • 𝔽.h)) : Set (ℕ → V)) := by
  obtain ⟨Q, h⟩ := exists_folds 𝔸 (f := 𝕍.σ.comp 𝔽.val) ev fun a i =>
    ((Variety.lies_ev a).apart ((𝕍.scalar i).mono 𝕍.subset) Variety.disjoint_halves).commute
  have st g S T : ∀ ξ ∈ N.sec g, Q.E S T • ξ ∈ N.sec g :=
    (h S T).elim fun a e => e ▸ N.smul_mem g ((Variety.lies_ev a).mono Variety.disjoint_halves.subset_compl_right)
  refine ((Q.map (diag φ)).acyclic_iff (V := fun k => moduleProduct φ (N.sec (g + k • 𝔽.h))) fun S T k _ => diag_mem (st _ S T)).2 fun k v m z => ?_
  simp only [Folds.map_d, Folds.map_e, smul_smul, ← map_mul] at z ⊢
  obtain ⟨⟨_, a⟩, _, b⟩ := And.intro (N.seen (g + k • 𝔽.h)) (N.seen (g + (k + 1) • 𝔽.h))
  refine tensor_map_each.le (diag_mem (fun ξ n => ?_) (mem_tensor_inf_ker (N.fg _) a b (fun ξ n => ?_) m z))
  · simpa only [smul_smul] using! (Q.acyclic_iff (V := fun k => N.sec (g + k • 𝔽.h)) fun S T k => st _ S T).1 (N.exact g) k ξ n.1 ((smul_smul ..).trans n.2)
  · rw [mul_smul]; exact Q.d_mem (st _) (N.step g k) (Q.e_mem (st _) _ n)

abbrev Source.sheaf : Sheaf 𝔽 R :=
  have len g : moduleLength R (moduleProduct M.φ (N.sec g)) = moduleLength R M.V * Rk (N.sec g) ⊥ :=
    (N.seen g).elim fun _ s => by simpa using s.gauge_moduleProduct_bot (φ := M.φ) (ParametrisedFamilies.gauge R) (by simpa using M.fin) (N.fg g)
  { M := ℕ → M.V
    act := (diag M.φ).comp 𝕍.σ
    sec g := moduleProduct M.φ (N.sec g)
    act_mem a := diag_mem fun _ => N.act_mem a
    exact := N.acyclic_ten_sec 𝕍
    chi := (moduleLength R M.V).toReal • N.chi
    finite g := len g ▸ ENNReal.mul_ne_top M.fin (Rk_ne_top (N.fg g) _)
    len_sec g := by simp [len g, N.rank g] }

abbrev Ambient.points {X} (h : Stable (M.φ '' .range 𝕍.σ) X) : Sheaf 𝔽 R :=
  have st a : ∀ v ∈ X, M.φ (𝕍.σ a) v ∈ X := h _ ⟨_, ⟨_, rfl⟩, rfl⟩
  { M := M.V
    act := M.φ.comp 𝕍.σ
    sec _ := X
    act_mem _ := st _ _
    exact _ c m z := by
      obtain ⟨b, e⟩ := 𝔽.span
      let f := (M.φ.comp 𝕍.σ).comp 𝔽.val
      let := Module.compHom M.V (f.comp (Subring.center B).subtype)
      have k i T : kos 𝔸 f (M.φ.comp 𝕍.σ (b i) • Koszul.contract i c ·) T = M.φ.comp 𝕍.σ (b i * 𝔽.val (𝔸.x i)) • c T := by
        have k : kos 𝔸 f (Koszul.contract i c) T + Koszul.contract i (kos 𝔸 f c) T = f (𝔸.x i) • c T := Koszul.d_contract (coord 𝔸) i c T
        rw [show kos 𝔸 f c = 0 from z, show Koszul.contract i (0 : Finset (Fin (r + 1)) → M.V) T = 0 by simp [Koszul.contract], add_zero] at k
        rw [kos_smul (f := f) fun j => (𝔽.central j (b i)).symm.map (M.φ.comp 𝕍.σ), k, map_mul, mul_smul]; rfl
      refine ⟨∑ i, (M.φ.comp 𝕍.σ (b i) • Koszul.contract i c ·), fun T => ?_, funext fun T => ?_⟩
      · rw [Finset.sum_apply]
        refine X.sum_mem fun i _ => st _ _ ?_
        rw [Koszul.contract]; split; exacts [zero_mem _, zsmul_mem (show c _ ∈ X from m _) _]
      · rw [map_sum, Finset.sum_apply]
        exact (Finset.sum_congr rfl fun i _ => k i T).trans (by rw [← Finset.sum_smul, ← map_sum, e, map_one, one_smul])
    chi := (moduleLength R X).toReal • point
    finite _ := ne_top_of_le_ne_top M.fin (moduleLength_submodule_le X)
    len_sec _ := by simp }

def Source.hom (M M' : Carrier K R) (f : M.V →ₗ[R] M'.V) (h : ∀ x v, f (M.φ x v) = M'.φ x (f v)) : N.sheaf 𝕍 M ⟶ N.sheaf 𝕍 M' :=
  ⟨f.compLeft ℕ, fun _ _ => funext fun _ => h .., fun _ => moduleProduct_le_iff (Y := .comap (f.compLeft ℕ) _).2 fun ξ m v =>
    mem_comap.2 ((funext fun _ => h .. : f.compLeft ℕ (vec M.φ ξ v) = vec M'.φ ξ (f v)) ▸ vec_mem m _)⟩

def Source.times (N' : Source 𝔽 𝕍.σ (.range odd)) (c : ∀ a, Commute x (𝕍.σ a)) (l : ∀ g, ∀ ξ ∈ N.sec g, x • ξ ∈ N'.sec g) : N.sheaf 𝕍 M ⟶ N'.sheaf 𝕍 M :=
  ⟨diag M.φ x, fun a (w : ℕ → M.V) => funext fun i => congr($((c a).map M.φ) (w i)), fun g _ => diag_mem (l g)⟩

theorem Source.short_times {Z N' : Source 𝔽 𝕍.σ (.range odd)} (c : ∀ a, Commute x (𝕍.σ a))
    (k : ∀ g, Z.sec g = N.sec g ⊓ (each x).ker ∧ N'.sec g = (N.sec g).map (each x)) :
    ∃ u : Z.sheaf 𝕍 M ⟶ N.sheaf 𝕍 M, Filtered.Short u (N.times 𝕍 M N' c fun g ξ m => (k g).2.ge ⟨ξ, m, rfl⟩) :=
  have h g := tensor_short_exact (φ := M.φ) (N.fg g) (N.seen g).choose_spec (N'.seen g).choose_spec (k g)
  ⟨Z.times 𝕍 M N (x := 1) (by simp) fun g ξ m => by simpa using ((k g).1.le m).1,
    .of_eq (by simp [Source.times, Module.End.coe_one, Function.injective_id]) (fun g => .trans (by simp [Source.times, Module.End.one_eq_id]) (h g).1) fun g => (h g).2.symm⟩

theorem Source.short {X} (h : Stable (.range M.φ) X) :
    Filtered.Short (N.hom 𝕍 (M.sub h) M X.subtype fun _ _ => rfl) (N.hom 𝕍 M (M.quot h) X.mkQ fun _ _ => rfl) where
  zero _ y _ := funext fun i => (Quotient.mk_eq_zero X).2 (y i).2
  inj _ _ _ z := funext fun i => Subtype.ext (congrFun z i)
  mid g y m z := by
    obtain ⟨F, s⟩ := N.seen g
    obtain ⟨w, n, e⟩ := s.exists_frame (N.fg g)
    exact ⟨∑ k, vec (M.sub h).φ (w k) ⟨y k, (Quotient.mk_eq_zero X).1 (congrFun z k)⟩, sum_mem fun k _ => vec_mem (n k) _,
      (map_sum ..).trans (Grand.Lift.sum_vec_eq_of_mem_moduleProduct e m)⟩
  onto _ := moduleProduct_le_iff (Y := .map (X.mkQ.compLeft ℕ) _).2 fun _ m => X.mkQ_surjective.forall.2 fun v => ⟨_, vec_mem m v, rfl⟩

end FormsAsCovers.Near.Lift
