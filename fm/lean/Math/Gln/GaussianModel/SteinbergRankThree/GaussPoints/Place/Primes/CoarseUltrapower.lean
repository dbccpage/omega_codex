import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.PureSequences
import Gln.GaussianModel.MaassForms.Reduction.Valuation.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Seq
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Maass Maass.Remote Filter Topology
open GaussianFoundations.Motives (RegularPlace)
open Maass.Reduction (Coarse)
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {F : SubField L} {𝒰 : Ultrafilter ℕ} {s d : ℝ}

variable (𝒰) in
def ultralimitAut {K : Lin} [Tensor K] : (ℕ → Aut K) →* Aut (FieldUltrapower 𝒰 K) := MonoidHom.toHomUnits
  ⟨⟨fun g => ultralimitMap 𝒰 fun n => (g n).1, by simpa using ultralimitMap_ofMat (𝒰 := 𝒰) (K := fun _ => K) (1 : Mat Unit Unit)⟩,
    fun g h => ultralimitMap_comp (fun n => (h n).1) fun n => (g n).1⟩

theorem graph_ultralimitAut {K : Lin} [Tensor K] (g : ℕ → Aut K) : (ultralimitAut 𝒰 g).1.graph = ulim 𝒰 fun n => (g n).1.graph := (ultralimit_graph ..).symm

theorem divide_eq {K : Lin} (τ : Aut K) (f : Mat ι κ) (X) :
    divide τ f X = X.comap .fst ⊓ inter fun k : κ => τ⁻¹.1.graph.comap (.pair ((Mat.pull fun _ => k).comp (f.comp .fst)) (.pull fun _ => .inr k)) := by
  ext; simp [divide, Lin.Map.mem_graph, diag_apply, funext_iff, Unique.forall_iff]

theorem map_divide {K K' : Lin} (φ : Hom K K') (τ) (f : Mat ι κ) (X) : φ (divide τ f X) = divide (mapAut φ τ) f (φ X) := by
  simp only [divide_eq, ← map_inv, val_mapAut]; simp

theorem divide_ultralimitAut_udiag {K : Lin} [Tensor K] (g : ℕ → Aut K) (f : Mat ι κ) (X) :
    divide (ultralimitAut 𝒰 g) f (udiag 𝒰 K X) = ulim 𝒰 fun n => divide (g n) f X := by
  simp only [divide_eq, ← map_inv, graph_ultralimitAut]; simp

variable (F) in
def up : (ℕ → Aut F.lin) →* ℕ → Aut L := (mapAut F.incl.toHom).compLeft ℕ

theorem graph_up (g n) : (up F g n).1.graph = F.incl (g n).1.graph := (Hom.map_graph ..).symm

theorem exists_mapAut {τ : Aut L} (m : F.HasMap τ.1) : ∃ g, mapAut F.incl.toHom g = τ := by
  have e {a : L.Map Unit Unit} (m : F.HasMap a) : F.incl.onEnd Unit (F.toLin.onMap a) = a :=
    Lin.Map.graph_injective ((Hom.map_graph ..).symm.trans (by rw [F.toLin.graph_onMap m]; exact F.incl_toLin m))
  have i : Function.Injective (F.incl.onEnd Unit) := fun a b e =>
    Lin.Map.graph_injective (F.incl.eq_iff.1 (by simp only [Hom.map_graph]; exact congrArg _ e))
  have n : F.HasMap τ⁻¹.1 := (autOver F.toClass).inv_mem m
  exact ⟨⟨F.toLin.onMap τ.1, F.toLin.onMap τ⁻¹.1, i (by rw [map_mul, e m, e n]; simp), i (by rw [map_mul, e m, e n]; simp)⟩, Units.ext (e m)⟩

variable [Sheaves L] [Places L] [HasCopies L] {v : L.Place}

theorem exists_pos_up (h : HasScale F v) (p : 0 < s) : ∃ g, Pos v s (up F g) := by
  obtain ⟨τ, k, m⟩ := exists_pos h p
  choose g e using fun n => exists_mapAut (m n)
  exact ⟨g, (funext e : up F g = τ) ▸ k⟩

theorem IsPure.map (r : RegularPlace v) (h : HasScale F v) {g} (k : IsPure v s (up F g)) (φ : Hom F.lin F.lin) (p : 0 < d)
    (e : ∀ (X : F.lin.Sub (Unit ⊕ Unit)) ⦃a⦄, 0 ≤ a → rkAt v (d * a) .snd (F.incl (φ X)) = rkAt v a .snd (F.incl X)) :
    IsPure v (d * s) (up F ((mapAut φ).compLeft ℕ g)) := by
  have eq (g n) {a} (z : 0 ≤ a) : low v a (up F ((mapAut φ).compLeft ℕ g) n) = low v (a / d) (up F g n) := by
    rw [low, low, graph_up, graph_up, ← e _ (div_nonneg z p.le), mul_div_cancel₀ _ p.ne', φ.map_graph]; rfl
  have pos {s g} (k : Pos v s (up F g)) : IsPure v (d * s) (up F ((mapAut φ).compLeft ℕ g)) := Pos.isPure r h
    ⟨mul_pos p k.pos, fun z l => by simpa only [eq _ _ z] using k.lo (div_nonneg z p.le) ((div_lt_iff₀' p).2 l),
      fun l => by simpa only [eq _ _ ((mul_pos p k.pos).trans l).le] using k.hi ((lt_div_iff₀' p).2 l)⟩
  obtain ⟨β, b⟩ := exists_pos_up h (s := |s| + 1) (by positivity)
  have := k.mul h (b.isPure r h)
  rw [← map_mul] at this
  convert (pos (this.pos r h (by linarith [neg_abs_le s]))).mul h (pos b).inv using 1
  exacts [by ring, by simp only [map_mul, mul_inv_cancel_right]]

variable {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (c : Coarse N v 𝒰) (u : ↑𝒰 ≤ (atTop : Filter ℕ))
include u

theorem le_coarse {f : Mat ι κ} {X : ℕ → N.field.lin.Sub ι}
    (h : ∀ a > 0, ∃ y, (∀ n, y n ≤ rkAt v a f (N.field.incl (X n))) ∧ Tendsto y atTop (𝓝 d)) : d ≤ rk ((c.ρ (ulim 𝒰 X)).map f) :=
  ge_of_tendsto (c.tendsto_rk f X) (eventually_mem_nhdsWithin.mono fun a p =>
    let ⟨_, l, t⟩ := h a p; le_of_tendsto_of_tendsto' (t.mono_left u) (tendsto_limUnder_rkAt ..) l)

theorem coarse_le {f : Mat ι κ} {X : ℕ → N.field.lin.Sub ι} {a y} (p : 0 < a) (l : ∀ n, rkAt v a f (N.field.incl (X n)) ≤ y n)
    (t : Tendsto y atTop (𝓝 d)) : rk ((c.ρ (ulim 𝒰 X)).map f) ≤ d :=
  le_of_tendsto (c.tendsto_rk f X) (mem_of_superset (Ioc_mem_nhdsGT p) fun _ m =>
    le_of_tendsto_of_tendsto' (tendsto_limUnder_rkAt ..) (t.mono_left u) fun n => (monotone_rkAt _ _ _ m.2).trans (l n))

variable (r : RegularPlace v) (h : HasScale N.field v)

def ruler : Ruler c.ρ where
  Pure s τ := ∃ g, IsPure v s (up N.field g) ∧ ultralimitAut 𝒰 g = τ
  exists_pure s := by
    obtain ⟨α, a⟩ := exists_pos_up h (s := s + (|s| + 1)) (by linarith [neg_abs_le s])
    obtain ⟨β, b⟩ := exists_pos_up h (s := |s| + 1) (by positivity)
    exact ⟨_, α * β⁻¹, by simpa only [map_mul, map_inv, add_neg_cancel_right] using (a.isPure r h).mul h (b.isPure r h).inv, rfl⟩
  copy := by
    rintro s _ π ⟨g, k, rfl⟩
    refine ⟨_, one_mul s ▸ k.map r h (perm π).toHom one_pos (by simp), Units.ext (Lin.Map.graph_injective ?_)⟩
    rw [val_mapAut, ← Hom.map_graph, graph_ultralimitAut, graph_ultralimitAut, ← ultralimit_perm]; simp only [Hom.map_graph]; rfl
  inv := by rintro s _ ⟨g, k, rfl⟩; exact ⟨g⁻¹, by simpa using k.inv, map_inv ..⟩
  mul := by rintro s t _ _ ⟨g, k, rfl⟩ ⟨g', k', rfl⟩; exact ⟨g * g', by simpa using k.mul h k', map_mul ..⟩
  unit := by
    rintro _ ⟨g, k, rfl⟩
    have : 1 ≤ rk ((c.ρ (ultralimitAut 𝒰 g⁻¹).1.graph).map .snd) := graph_ultralimitAut (𝒰 := 𝒰) g⁻¹ ▸
      le_coarse c u fun a p => ⟨_, fun n => by rw [← graph_up, map_inv], k.inv.hi r h (a := a) (by simp) (by simpa)⟩
    rw [pol_eq, sub_nonpos]
    refine le_trans (by simp) (this.trans (rk_mono fun w m => ?_))
    obtain ⟨y, m⟩ := mem_map_snd.1 m
    exact mem_map_fst.2 ⟨y, by simpa using rel_mat m (ultralimitAut 𝒰 g).1.graph .snd .fst (by simp [← Lin.Map.mul_apply])⟩
  zero := by
    rintro s _ ⟨g, k, rfl⟩ p
    have : rk ((c.ρ (ultralimitAut 𝒰 g).1.graph).map .snd) ≤ 0 := graph_ultralimitAut (𝒰 := 𝒰) g ▸
      coarse_le c u (half_pos p) (fun n => by rw [← graph_up]) ((k.pos r h p).lo (half_pos p).le (half_lt_self p))
    exact .of_le fun y w m => (mem_bot.1 ((rk_eq_zero.1 (this.antisymm (rk_nonneg _))).le (mem_map_snd.2 ⟨y, m⟩))).symm

theorem scalesPos {τ : ℝ → Aut _} (k : ∀ s, (ruler c u r h).Pure s (τ s)) (f : Mat ι κ) (X) :
    ScalesPos 1 (rkAt v · f (N.field.incl X)) fun s => upTo c.ρ (τ s) f (udiag 𝒰 _ X) := fun s t p l => by
  simp only [one_mul, upTo]
  obtain ⟨α, a, e⟩ := k s; obtain ⟨β, b, e'⟩ := k t
  rw [← divide, ← divide, ← e, ← e', divide_ultralimitAut_udiag, divide_ultralimitAut_udiag]
  obtain ⟨γ, g, -⟩ := exists_pos h (half_pos (sub_pos.2 l))
  refine ⟨le_coarse c u fun δ _ => ⟨fun n => rkAt v s f (N.field.incl X) - Nat.card κ * low v s (up _ β n), fun n => ?_, ?_⟩,
    coarse_le c u (half_pos g.pos) (fun n => le_of_eq_of_le (by rw [map_divide]; rfl)
      (divide_le r (p.trans l).le (up _ α n) (γ n) f (N.field.incl X) (half_pos g.pos).le)) ?_⟩
  · rw [map_divide]; exact sub_le_iff_le_add.2 (le_divide r p.le ..)
  · simpa using (((b.pos r h (p.trans l)).lo p.le l).const_mul _).const_sub _
  · simpa using ((((((a.mul h (g.isPure r h)).hi r h (a := t) (by linarith) (by linarith)).const_sub 1).const_mul (Nat.card κ : ℝ)).const_add _).add
      ((g.lo (half_pos g.pos).le (half_lt_self g.pos)).const_mul (Nat.card κ : ℝ)))

end SteinbergRankThree.Gauss.Primes.Seq
