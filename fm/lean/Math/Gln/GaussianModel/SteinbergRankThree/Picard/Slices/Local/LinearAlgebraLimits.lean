import Gln.GaussianModel.Foundations.Classes.GraphMaps
import Mathlib.Order.Filter.Germ.Basic

namespace SteinbergRankThree.Picard.Local
open GaussianFoundations Lin.Sub Filter

variable {Ω ι κ : Type} (U : Filter Ω) {L : Ω → Lin}

def germs {M : Ω → Type} [∀ ω, AddCommGroup (M ω)] (X : ∀ ω, AddSubgroup (M ω)) : AddSubgroup (∀ ω, M ω) where
  carrier := {x | ∀ᶠ ω in U, x ω ∈ X ω}
  zero_mem' := .of_forall fun ω => zero_mem (X ω)
  add_mem' h k := (Eventually.and h k).mono fun _ h => add_mem h.1 h.2
  neg_mem' h := Eventually.mono h fun _ h => neg_mem h

def germ₀ : (∀ ω, ι → (L ω).M) →+ (ι → (∀ ω, (L ω).M) ⧸ germs U fun ω => (⊥ : AddSubgroup (L ω).M)) :=
  .mk' (fun x i => QuotientAddGroup.mk (x · i)) fun _ _ => rfl

theorem germ₀_surjective : Function.Surjective (germ₀ (ι := ι) (L := L) U) := fun y => by
  choose x h using fun i => QuotientAddGroup.mk_surjective (y i)
  exact ⟨fun ω i => x i ω, funext h⟩

theorem app_germ₀ (f : Mat ι κ) (x : ∀ ω, ι → (L ω).M) : f.app (germ₀ U x) = germ₀ U fun ω => f.app (x ω) := by
  ext k; refine (f.app_natural (QuotientAddGroup.mk' _) (fun i ω => x ω i) k).trans (congrArg QuotientAddGroup.mk (funext fun ω => ?_))
  exact (f.app_natural (Pi.evalAddMonoidHom (fun ω => (L ω).M) ω) (fun i ω => x ω i) k).symm

def lim₀ (X : ∀ ω, (L ω).Sub ι) := (germs U fun ω => (X ω).group).map (germ₀ U)

variable [Finite ι] [Finite κ] {U} {X Y : ∀ ω, (L ω).Sub ι} {x y : ∀ ω, ι → (L ω).M}

theorem germ₀_eq : germ₀ U x = germ₀ U y ↔ ∀ᶠ ω in U, x ω = y ω := by
  simp only [funext_iff, eventually_all]
  exact forall_congr' fun i => QuotientAddGroup.eq_iff_sub_mem.trans (eventually_congr (.of_forall fun ω => sub_eq_zero))

theorem mem_lim₀ : germ₀ U x ∈ lim₀ U X ↔ ∀ᶠ ω in U, x ω ∈ X ω :=
  ⟨fun ⟨_, h, e⟩ => (Eventually.and h (germ₀_eq.1 e)).mono fun _ h => h.2 ▸ h.1, fun h => ⟨x, h, rfl⟩⟩

theorem lim₀_map (f : Mat ι κ) : (lim₀ U fun ω => (X ω).map f) = (lim₀ U X).map f.app := by
  ext y; obtain ⟨y, rfl⟩ := germ₀_surjective U y
  rw [mem_lim₀, AddSubgroup.mem_map, (germ₀_surjective U).exists]
  simp only [mem_lim₀, app_germ₀, germ₀_eq, ← eventually_and, Lin.Sub.mem_map]; exact skolem

theorem lim₀_comap (f : Mat κ ι) : (lim₀ U fun ω => (X ω).comap f) = (lim₀ U X).comap f.app := by
  ext y; obtain ⟨y, rfl⟩ := germ₀_surjective U y
  simp only [mem_lim₀, app_germ₀, AddSubgroup.mem_comap, Lin.Sub.mem_comap]

variable (U L) in
def limit : Lin where
  M := (∀ ω, (L ω).M) ⧸ germs U fun ω => (⊥ : AddSubgroup (L ω).M)
  IsSub Y := ∃ X, lim₀ U X = Y
  top := ⟨fun _ => ⊤, by ext y; obtain ⟨y, rfl⟩ := germ₀_surjective U y; simp [mem_lim₀]⟩
  inf := by
    rintro _ _ _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; refine ⟨fun ω => X ω ⊓ Y ω, ?_⟩
    ext y; obtain ⟨y, rfl⟩ := germ₀_surjective U y; simp [mem_lim₀]
  map := by rintro _ _ _ _ f _ ⟨X, rfl⟩; exact ⟨_, lim₀_map f⟩
  comap := by rintro _ _ _ _ f _ ⟨X, rfl⟩; exact ⟨_, lim₀_comap f⟩

variable (U) in
def germ : (∀ ω, ι → (L ω).M) →+ (ι → (limit U L).M) := germ₀ U

variable (U X) in
def lim : (limit U L).Sub ι := ⟨lim₀ U X, X, rfl⟩

omit [Finite ι] in
theorem germ_surjective : Function.Surjective (germ (ι := ι) (L := L) U) := germ₀_surjective U

theorem germ_eq : germ U x = germ U y ↔ ∀ᶠ ω in U, x ω = y ω := germ₀_eq

theorem mem_lim : germ U x ∈ lim U X ↔ ∀ᶠ ω in U, x ω ∈ X ω := mem_lim₀

omit [Finite ι] in
theorem lim_surjective : Function.Surjective (lim (ι := ι) (L := L) U) := by rintro ⟨_, X, rfl⟩; exact ⟨X, rfl⟩

theorem lim_le : lim U X ≤ lim U Y ↔ ∀ᶠ ω in U, X ω ≤ Y ω := by
  refine ⟨fun h => ?_, fun h => germ_surjective.forall.2 fun x m => mem_lim.2 ((mem_lim.1 m).mp (h.mono fun _ h m => h m))⟩
  have k ω : ∃ x ∈ X ω, x ∈ Y ω → X ω ≤ Y ω := by
    by_cases l : X ω ≤ Y ω
    · exact ⟨0, zero_mem _, fun _ => l⟩
    · obtain ⟨x, m, n⟩ := SetLike.not_le_iff_exists.1 l; exact ⟨x, m, fun m => (n m).elim⟩
  choose x m k using k
  exact (mem_lim.1 (h (mem_lim.2 (.of_forall m)))).mono k

theorem lim_pi (X : κ → ∀ ω, (L ω).Sub ι) : (Lin.Sub.pi fun k => lim U (X k)) = lim U fun ω => .pi (X · ω) := by
  ext y; obtain ⟨y, rfl⟩ := germ_surjective y
  simp only [mem_lim, Lin.Sub.mem_pi, eventually_all]; exact forall_congr' fun k => mem_lim (x := fun ω i => y ω (k, i))

theorem exists_map (f : ∀ ω, (L ω).Map ι κ) : ∃ g : (limit U L).Map ι κ, ∀ x, g (germ U x) = germ U fun ω => f ω (x ω) := by
  choose s h using germ_surjective (ι := ι) (L := L) (U := U)
  have e x : (germ U fun ω => f ω (s (germ U x) ω)) = germ U fun ω => f ω (x ω) := germ_eq.2 ((germ_eq.1 (h _)).mono fun ω e => by rw [e])
  refine ⟨⟨fun x => germ U fun ω => f ω (s x ω), lim U fun ω => (f ω).graph, fun x y => ?_⟩, e⟩
  obtain ⟨x, rfl⟩ := germ_surjective x; obtain ⟨y, rfl⟩ := germ_surjective y
  have k : Sum.elim (germ U x) (germ U y) = germ U fun ω => Sum.elim (x ω) (y ω) := by ext (i | i) <;> rfl
  rw [e, germ_eq, Lin.Sub.Rel, k, mem_lim]; exact eventually_congr (.of_forall fun _ => Lin.Map.rel_graph)

structure Size (L : Lin) (V : Type) [AddCommGroup V] where
  rk {ι : Type} [Finite ι] : L.Sub ι → V
  rel {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ)) : rk (R.map .fst) + rk (R.comap .inr) = rk (R.map .snd) + rk (R.comap .inl)
  pi {κ : Type} [Fintype κ] (X : κ → L.Sub Unit) : rk (.pi X) = ∑ k, rk (X k)

variable (U L) in
theorem exists_size [∀ ω, Ranked (L ω)] : ∃ r : Size (limit U L) (Germ U ℝ), ∀ X : ∀ ω, (L ω).Sub Unit, r.rk (lim U X) = ↑(fun ω => rk (X ω)) := by
  let r {ι : Type} [Finite ι] (X : (limit U L).Sub ι) : Germ U ℝ := ↑(fun ω => rk ((lim_surjective X).choose ω))
  have e {ι : Type} [Finite ι] (X : ∀ ω, (L ω).Sub ι) : r (lim U X) = ↑(fun ω => rk (X ω)) := by
    have h := (lim_surjective (lim U X)).choose_spec
    exact Germ.coe_eq.2 (((lim_le.1 h.le).and (lim_le.1 h.ge)).mono fun _ h => congrArg rk (h.1.antisymm h.2))
  have m {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : ∀ ω, (L ω).Sub ι) : (lim U X).map f = lim U fun ω => (X ω).map f :=
    Lin.Sub.ext (AddSubgroup.ext_iff.1 (lim₀_map f).symm)
  have c {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) (X : ∀ ω, (L ω).Sub ι) : (lim U X).comap f = lim U fun ω => (X ω).comap f :=
    Lin.Sub.ext (AddSubgroup.ext_iff.1 (lim₀_comap f).symm)
  refine ⟨⟨r, fun R => ?_, fun X => ?_⟩, e⟩
  · obtain ⟨R, rfl⟩ := lim_surjective R
    simp only [m, c, e, ← Germ.coe_add, Pi.add_def, rk_map_fst_add, rk_map_snd_add]
  · obtain ⟨X, rfl⟩ := lim_surjective.comp_left X
    simp only [Function.comp_def, lim_pi, e, rk_pi, ← Finset.sum_fn]; exact map_sum (Germ.coeAddHom U) ..

end SteinbergRankThree.Picard.Local
