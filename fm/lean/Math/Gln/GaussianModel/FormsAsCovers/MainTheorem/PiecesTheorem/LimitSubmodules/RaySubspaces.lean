import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.ShallowSubmodulesLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.AmpleScalarBound

noncomputable section
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda hiding stack blocks along
open Inner.Folding (fresh)

local notation "I" => ℕ × ℕ × ℕ

variable {F P ρ κ α : Type} [OpField F] [Divisors P] [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] [Fintype α] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}
  [Consts Y.C F] {S : Exchange Y.C F} (T : NearSectionPair H S) {V : Wide Y H} (K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)) {g h : Deg H} {l : ρ → ℕ} {U : Set Site}

theorem smul_central (γ : 𝔖) (z : Subring.center Y.Ring) : γ • z.1 = z := by
  obtain ⟨θ, _, _, _, a, b⟩ := Y.hasSwaps γ z
  rw [← b, Subring.mem_center_iff.1 z.2 θ, mul_assoc, a, mul_one]

def acting (s : I → Y.Ring) : Y.flat.Fn := od (Y.seq (QuaternionForms.move T.free s))

theorem acting_central (z : Subring.center Y.Ring) : acting T (fun _ => z) = Y.steady z := by
  obtain ⟨⟨γ, e⟩, δ, f⟩ := And.intro (exists_move_eq T.free fun _ : I => z.1) (exists_move_eq TestsBoundedBy.odd (Y.steady z))
  have k (γ : 𝔖) : (γ • fun _ : I => z.1) = fun _ => z.1 := funext fun _ => smul_central γ z
  rw [acting, e, k]; exact f.trans ((seq_smul ..).symm.trans (congrArg _ (k δ)))

@[simp] theorem acting_zero : acting T 0 = 0 := (acting_central T 0).trans (map_zero _)

theorem wideMul_acting_one_apply (a v) : nearSectionMul V a a (acting T 1) v = v := by
  rw [show acting T 1 = 1 from (acting_central T 1).trans (map_one _), nearSectionMul, sub_self, Tests.Filtration.of_one, RamanujanBound.GrMod.act_one]; rfl

variable (V g) in
abbrev operator (s : blocks Y (l · • h)) := odds V (g + l · • h) (g + l · • h) (T.spread s)

theorem operator_apply (s : blocks Y (l · • h)) (v i) : operator T V g s v i = ∑ j, nearSectionMul V _ (g + l i • h) (acting T (s.1 i j)) (v j) := nearSectionBlockMap_apply ..

def alone (i j : ρ) (s : I → Y.Ring) (m : ∀ q, s q ∈ Y.all.sec ↑(l i • h - l j • h)) : blocks Y (l · • h) := ⟨.single i j s, fun a b q => by
  rw [Matrix.single_apply]; split; exacts [by obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact m q, zero_mem _]⟩

theorem operator_single (i j : ρ) (s m v) : operator T V g (alone (l := l) (h := h) i j s m) v = Pi.single i (nearSectionMul V _ (g + l i • h) (acting T s) (v j)) := funext fun k => by
  rw [operator_apply, Fintype.sum_eq_single j fun _ n => by simp [alone, n.symm]]
  obtain rfl | n := eq_or_ne i k
  exacts [by simp [alone], by simp [alone, n]]

variable (Z : Submodule Y.flat.Cᵐᵒᵖ (∀ r, V.obj (g + l r • h)))

variable (U) in
def along (a : ℕ) : Submodule Y.flat.Cᵐᵒᵖ (V.obj (g + a • h)) :=
  K _ ⊔ ⨆ (r) (s : {s : I → Y.Ring // (∀ q, s q ∈ Y.all.sec ↑(a • h - l r • h)) ∧ acting T s ∈ Y.wideSec ↑(a • h - l r • h) ∧ Lies Uᶜ s}),
    (Z.map (.proj r)).map (nearSectionMul V _ _ (acting T s.1))

theorem acting_mem {D s} (m : s ∈ Y.all.sec D) : acting T (fun _ => s) ∈ Y.wideSec D := auxMap_mem (map_move _ Y.seq seq_smul (fun _ => s) ▸ move_mem _ (steady_mem m))

theorem acting_mul (s t : I → Y.Ring) : acting T s * acting T t = acting T (s * t) := by
  simp only [acting, map_move _ Y.seq seq_smul]; exact ((od.comp ((moveHom T.free).comp Y.seq)).map_mul s t).symm

variable (U) in
def IsFreshKept : Prop := ∀ s ∈ fresh Y (l · • h) U, Z ≤ Z.comap (operator T V g s)

theorem single_fresh {i j : ρ} {s m} (o : Lies Uᶜ s) : alone i j s m ∈ fresh Y (l · • h) U :=
  o.of fun γ e => (Matrix.smul_single ..).trans (congrArg _ e)

def place (f : κ → ρ) (x : κ → κ → Subring.center Y.Ring) (m : ∀ i j, (x i j).1 ∈ Y.all.sec ↑(l (f i) • h - l (f j) • h)) : blocks Y (l · • h) :=
  ∑ i, ∑ j, alone (f i) (f j) (fun _ => x i j) fun _ => m i j

theorem operator_place {f : κ → ρ} (inj : f.Injective) (x m v) : operator T V g (place (l := l) (h := h) f x m) v =
    ∑ i, Pi.single (f i) (nearSectionBlockMap V (fun _ => .id) (fun i => g + l (f i) • h) (fun i => g + l (f i) • h) (Y.steady <| x · ·) (v <| f ·) i) := funext fun r => by
  have val (r s) : (place (l := l) (h := h) f x m).1 r s = ∑ i, ∑ j, if f i = r ∧ f j = s then fun _ : I => (x i j).1 else 0 := by
    simp only [place, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]; rfl
  rw [operator_apply, Finset.sum_apply]
  obtain ⟨i, rfl⟩ | n := em (∃ i, f i = r)
  swap; · push Not at n; simp [val, n]
  rw [Fintype.sum_eq_single i fun _ n => Pi.single_eq_of_ne' (inj.ne n) _, Pi.single_eq_same, nearSectionBlockMap_apply]
  refine (Fintype.sum_of_injective f inj _ _ (fun s n => by simp [val, show ∀ j, f j ≠ s by simpa using n]) fun j => ?_).symm
  simp [val, inj.eq_iff, ite_and, acting_central]

namespace IsFreshKept
variable {T Z} (k : IsFreshKept T U Z)
include k

theorem along_eq (r) : along T K U Z (l r) = K _ ⊔ Z.map (.proj r) := congrArg _ <| le_antisymm (iSup₂_le fun t s => by
    rintro _ ⟨_, ⟨v, mem, rfl⟩, rfl⟩
    exact ⟨_, k _ (single_fresh (i := r) (j := t) (m := s.2.1) s.2.2.2) mem, by rw [operator_single]; exact Pi.single_eq_same ..⟩)
  (le_iSup₂_of_le r ⟨1, fun _ => Y.all.one_mem_sub _, acting_mem T (Y.all.one_mem_sub _), .of_fixed smul_one⟩ fun v m => ⟨v, m, wideMul_acting_one_apply T _ v⟩)

omit k in
theorem _root_.FormsAsCovers.Summit.Prime.Ends.along_keeps {a b s} (o : Lies Uᶜ s) (m : s ∈ Y.all.sec ↑(b • h - a • h)) (rel : K (g + a • h) ≤ (K _).comap (nearSectionMul V _ (g + b • h) (acting T fun _ => s))) :
    along T K U Z a ≤ (along T K U Z b).comap (nearSectionMul V _ _ (acting T fun _ => s)) := sup_le (rel.trans (Submodule.comap_mono le_sup_left)) <| iSup₂_le fun r t => by
  rintro _ ⟨v, mem, rfl⟩
  refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem ⟨(fun _ => s) * t.1, fun q => Y.all.mul_mem_sub (t.2.1 q) m,
    acting_mul T _ t.1 ▸ Y.wide.mul_mem_sub t.2.2.1 (acting_mem T m), (lies_prod.2 ⟨o, t.2.2.2⟩ : Lies _ (s, t.1)).of fun γ e =>
      (smul_mul' ..).trans (congrArg (fun p => (fun _ => p.1) * p.2) e)⟩ ⟨v, mem, ?_⟩))
  rw [wideMul_wideMul_apply V (by rw [add_sub_add_left_eq_sub]; exact t.2.2.1) (acting_mem T (by rwa [add_sub_add_left_eq_sub]))]
  exact congrArg (nearSectionMul V _ _ · v) (acting_mul T _ t.1).symm

theorem excess_place {f : κ → ρ} (inj : f.Injective) (x m) {b : κ → ℕ} (e : (l <| f ·) = b)
    (rel : ∀ i j, K (g + b j • h) ≤ (K _).comap (nearSectionMul V _ (g + b i • h) (Y.steady (x i j : Subring.center Y.Ring)))) :
    excess K (g + l · • h) (Z.map (operator T V g (place f x m))) =
      excess K (g + b · • h) ((Submodule.pi .univ (along T K U Z <| b ·)).map (nearSectionBlockMap V (fun _ => .id) (g + b · • h) (g + b · • h) (Y.steady <| x · ·))) := by
  subst e
  let ι : (∀ i, V.obj (g + l (f i) • h)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ r, V.obj (g + l r • h) := ∑ i, .single _ (fun r => V.obj (g + l r • h)) (f i) ∘ₗ .proj (φ := fun i => V.obj (g + l (f i) • h)) i
  let π : (∀ r, V.obj (g + l r • h)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ i, V.obj (g + l (f i) • h) := .pi (.proj <| f ·)
  have val (v) : ι v = ∑ i, Pi.single (f i) (v i) := LinearMap.sum_apply ..
  have back : (Submodule.pi .univ fun r => K (g + l r • h)).comap ι = .pi .univ fun _ => K _ := SetLike.ext fun v => by
    rw [Submodule.mem_comap, val]
    refine ⟨fun m i _ => ?_, fun m => sum_mem fun i _ => Submodule.le_comap_single_pi _ (m i trivial)⟩
    specialize m (f i) trivial
    rwa [Finset.sum_apply, Fintype.sum_eq_single i fun _ n => Pi.single_eq_of_ne' (inj.ne n) _, Pi.single_eq_same] at m
  have all : Submodule.pi .univ (fun i => along T K U Z (l (f i))) = Z.map π ⊔ .pi .univ fun _ => K _ := by
    simp only [k.along_eq]
    refine le_antisymm (fun v m => ?_) (sup_le (by rintro _ ⟨v, m, rfl⟩ i _; exact Submodule.mem_sup_right ⟨v, m, rfl⟩) (Submodule.pi_mono fun _ _ => le_sup_left))
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, p, _, ⟨z, q, rfl⟩, e⟩ := Submodule.mem_sup.1 (m i trivial)
    rw [← e, add_comm a, Pi.single_add]
    refine Submodule.add_mem_sup ⟨_, k _ (single_fresh (i := f i) (j := f i) (s := 1) (m := fun _ => Y.all.one_mem_sub _) (.of_fixed smul_one)) q, funext fun j => ?_⟩ (Submodule.le_comap_single_pi _ p)
    rw [operator_single, wideMul_acting_one_apply]
    obtain rfl | n := eq_or_ne j i
    exacts [by simp [π], by simp [π, n, inj.ne n]]
  rw [excess, excess, show operator T V g (place f x m) = ι ∘ₗ nearSectionBlockMap V (fun _ => .id) (fun i => g + l (f i) • h) (fun i => g + l (f i) • h) (Y.steady <| x · ·) ∘ₗ π from
    LinearMap.ext fun v => (operator_place T inj x m v).trans (val _).symm, Submodule.map_comp, Rk.map_left, back,
    all, Submodule.map_sup, Submodule.map_comp]
  refine congrArg _ ((Rk.mono_left le_sup_left).antisymm ((Rk.mono_left (sup_le_sup_left ?_ _)).trans (Rk.sup_self ..).le))
  rintro _ ⟨v, m, rfl⟩ i _
  rw [nearSectionBlockMap_apply]; exact Submodule.sum_mem _ fun j _ => rel i j (m j trivial)

end IsFreshKept

variable (V) in
abbrev old (J : Site ↪ Site) := Tests.Filtration.Map.res (⟨.id _, od.comp ((moveHom T.free).comp ((moveHom J).comp Y.steady)), fun {D s} m => auxMap_mem <| by
  obtain ⟨⟨γ, e⟩, δ, f⟩ := And.intro (exists_move_eq J (Y.steady s)) (exists_move_eq T.free (QuaternionForms.move J (Y.steady s)))
  exact Set.mem_of_eq_of_mem (f.trans (by rw [e, smul_smul]; exact (seq_smul ..).symm)) (steady_mem (Y.hasSwaps.copy (δ * γ) m))⟩ : Y.all.Map Y.wide H H) V

theorem act_eq_nearSectionMul (J) {a b : Deg H} {s} (m : s ∈ Y.all.sec ↑(b - a)) : ((old T V J).act a b (Y.all.of (b - a) s)).hom = nearSectionMul V a b (acting T (QuaternionForms.move J fun _ => s)) := by
  rw [acting, map_move _ Y.seq seq_smul, map_move _ Y.seq seq_smul]
  exact congrArg (V.act a b · |>.hom) ((congrArg _ (DirectSum.decompose_of_mem_same _ (Tests.Filtration.of_mem ..))).trans (Tests.Filtration.Map.alg_of _ m))

end FormsAsCovers.Summit.Prime.Ends
