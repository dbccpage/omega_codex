import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SideRank
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Join
open CategoryTheory RamanujanBound Ranks Tests.Filtration GenericFibreTheory.Rational
open Grand.Limit (Divisors)

section
variable {G B S C : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] (𝒜 : G → S) [GradedRing 𝒜] {a b : G}

def AreLinked (a b : G) : Prop := ∃ u : Bˣ, u.1 ∈ 𝒜 (b - a) ∧ u⁻¹.1 ∈ 𝒜 (a - b)

variable {𝒜}

theorem AreLinked.nsmul (n : ℕ) : AreLinked 𝒜 a b → AreLinked 𝒜 (n • a) (n • b)
  | ⟨u, x, y⟩ => ⟨u ^ n, smul_sub n b a ▸ SetLike.pow_mem_graded n x, smul_sub n a b ▸ SetLike.pow_mem_graded n y⟩

theorem AreLinked.same {R : Type} [Ring R] [BigLength R] {M M' : GrMod 𝒜 (Spaces R)} (f : M ⟶ M') :
    AreLinked 𝒜 a b → len (M.obj a) = len (M.obj b) ∧ isoError (f.app a) = isoError (f.app b)
  | ⟨u, x, y⟩ => by
    let e (M : GrMod 𝒜 (Spaces R)) : M.obj a ≅ M.obj b :=
      ⟨M.act a b u, M.act b a ↑u⁻¹, by simp [← M.act_mul _ _ x (sub_add_cancel ..)], by simp [← M.act_mul _ _ y (sub_add_cancel ..)]⟩
    exact ⟨len_congr (e M), by rw [isoError_eq, isoError_eq, len_congr (e M), len_congr (e M'), RamanujanBound.rank_congr (e M) (e M') (f.comm a b u)]⟩
end

theorem isRank_unit {ι : Type} {𝒰 : Ultrafilter ι} {r N} {L : ι → Stage r} {σ} (h : IsRank 𝒰 (L := L) N σ) {g : ∀ i, (L i).G} (am : ∀ i, Transport.IsAmple (L i).A (g i))
    (κ : ∀ i, Kind (L i).𝒜) (link : ∀ i, AreLinked (L i).𝒜 (L i).h (g i)) (unit : ∀ i, (L i).κ.unit = ∅) : letI L' i : Stage r := { L i with h := g i, ample := am i, κ := κ i }
    IsRank 𝒰 (L := L') N σ ∧ ∀ ⦃M⦄, IsFit 𝒰 (L := L') N M → IsFit 𝒰 (L := L) N M := by
  refine (fun fit => ⟨⟨fun t a b => h.ext t (fit a) (fit b), fun a b => h.sum (fit a) (fit b), fun f a b l => h.near f (fit a) (fit b)
    (l.mono fun i => (Finset.sum_congr rfl fun n _ => (((link i).nsmul n).same (f i)).2).trans_le)⟩, fit⟩ : (∀ ⦃M⦄, _ → IsFit 𝒰 (L := L) N M) → _) ?_
  exact fun M => .imp fun _ l => l.mono fun i l n m => ⟨(((link i).nsmul n).same (𝟙 (M i))).1.trans_le (l n m).1, by simp [Kind.Inverts, unit]⟩

variable {P : Type} [Divisors P] {d : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex}

theorem areLinked_scalar {n} (ψ : X.E n) {a b : Deg H} (e : (X.val n · ψ) = (b - a).1) : AreLinked (X.self.all.deg H) a b := by
  let x (ψ) : X.self.Ring := fun _ => .diag _ ((X.chart n).x ψ)
  have mem (ψ) : x ψ ∈ X.self.all.sec (X.val n · ψ) :=
    Summit.Model.Over.mem_of_chart (Y := X.self) (n := n) (Q := fun G => G ψ) (by fun_prop) ((X.self.variety n).unit_mem fun _ => le_rfl)
  have inv {φ ψ} (z : φ + ψ = 0) : x φ * x ψ = 1 := funext fun _ => by simp only [x, Pi.mul_apply, ← map_mul, ← AddChar.map_add_eq_mul, z]; simp
  have p := e ▸ mem ψ
  have q : x (-ψ) ∈ X.self.all.sec (a - b).1 := X.self.sec_le (fun v => by simp [congrFun e v]) (mem (-ψ))
  exact ⟨⟨X.self.all.of (b - a) (x ψ), X.self.all.of (a - b) (x (-ψ)), by rw [← of_mul p q (g'' := 0) (by abel), inv (by simp), of_one],
    by rw [← of_mul q p (g'' := 0) (by abel), inv (by simp), of_one]⟩, of_mem .., of_mem ..⟩

theorem exists_restrict {G G' B B' S S' R V : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [AddCommGroup G']
    [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] [Ring R] [BigLength R] [Gauged R] [AddCommGroup V] [Module R V]
    {φ : B →+* Module.End R V} {φ' : B' →+* Module.End R V} {F K : Sub 𝒜 φ} {A C : Sub 𝒜' φ'} (deg : G' →+ G) (f : B' →+* B) (mem) (fin : F.IsFinite)
    (same : ∀ g, ∀ x ∈ 𝒜' g, φ (f x) = φ' x) (rows : ∀ a, A.row a = F.row (deg a) ∧ C.row a = F.row (deg a) ⊓ K.row (deg a)) :
    ∃ u : A.sp C ⟶ (F.sp K).restrict deg f mem, ∀ a, isoError (u.app a) = 0 := by
  rw [fin.sp_eq, Sub.IsFinite.sp_eq (A := A) fun a => (rows a).1 ▸ fin _]
  let e (a) : (A.mod C).obj a ≅ (F.mod K).obj (deg a) := LinearEquiv.toModuleIso <| Submodule.Quotient.equiv _ _ (.ofEq _ _ (rows a).1) <| by
    ext v; simp [Submodule.map_equiv_eq_comap_symm, (rows a).2]
  refine ⟨GrMod.homMk (fun a => (ObjectProperty.isoMk _ ((toQuot R).mapIso (e a))).hom) fun a b x m => ?_, fun _ => isoError_of_isIso (Iso.hom _)⟩
  rw [GrMod.restrict_act _ _ mem _ m]
  refine ObjectProperty.hom_ext _ (((toQuot R).map_comp ..).symm.trans ((congrArg _ ?_).trans ((toQuot R).map_comp ..)))
  refine ModuleCat.hom_ext (LinearMap.ext ((Sub.cls_surjective a).forall.2 fun v => (congrArg (e b).hom (Sub.act_cls m v)).trans
    (.trans ?_ (Sub.act_cls (C := K) (map_sub deg b a ▸ mem _ _ m) ⟨v, (rows a).1.le v.2⟩).symm)))
  exact congrArg (Sub.cls (A := F) (C := K) _) (Subtype.ext (DFunLike.congr_fun (same _ x m).symm v.1))

theorem Side.Restricts.exists_hom {R : Type} [Ring R] [BigLength R] [Gauged R] {A : Side X₁ H R} {hom} {M : GrMod (X.self.all.deg H) _} (f : X₁.self.all.Map X.self.all H H)
    (h : A.Restricts (fun x => Grand.Variety.ev (X.self.fn (X.self.all.value x))) hom f.deg M) (same : ∀ s, X.self.fn (f.ring s) = hom (X₁.self.fn s)) :
    ∃ u : A.G.sp A.N ⟶ f.res M, ∀ a, isoError (u.app a) = 0 := by
  obtain ⟨φ, F, K, fin, rfl, acts, rows⟩ := h
  refine exists_restrict _ _ _ fin ?_ rows
  refine fun g x m => acts _ _ (congrArg _ (.trans ?_ (same (X₁.self.all.value x))))
  rw [← value_of (f.mem (value_mem m)), ← f.alg_of (value_mem m), of_value m]

end FormsAsCovers.Summit.Robustness.Join
