import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.Defs
import Gln.GaussianModel.Ramanujan.Cycles.BlowUp.HilbertSyzygy
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.Basic
import Gln.GaussianModel.Ramanujan.Cycles.FrobeniusGrading.Grading
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Ramanujan.Variety.Dimension.IntegralVarieties

noncomputable section
namespace RamanujanBound.Variety
open Function Test
variable {k : Type} [Field k] {X Y : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M]
  {C : X.Covering Γ} {D : Y.Covering Γ} {ρ : Representation ℂ Γ M}

theorem Blow.exists_bijective (f : Map Y X) (I : Ideal X.A) [X.Homog I] :
    ∃ u : f.pull (X.O.quot I) ⟶ Y.O.quot (I.map f.ring), Bijective u.hom := by
  let u := f.pullDesc (X.O.quot I) (Y.O.quot (I.map f.ring)) (Submodule.mapQ I _ f.ring.toSemilinearMap fun _ => Ideal.mem_map_of_mem f.ring)
    (by rintro g _ ⟨a, m, rfl⟩; exact ⟨_, f.map_mem m, rfl⟩)
  have e (a : X.A) : f.ring a • f.toPull (X.A ⧸ I) (Submodule.Quotient.mk 1) = f.toPull _ (Submodule.Quotient.mk a) := by
    rw [← LinearMap.map_smulₛₗ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  let v := Submodule.liftQ (I.map f.ring) (.toSpanSingleton Y.A _ (f.toPull (X.A ⧸ I) (Submodule.Quotient.mk 1)))
    (Ideal.map_le_iff_le_comap.2 fun a m => (e a).trans (by rw [(Submodule.Quotient.mk_eq_zero _).2 m, map_zero]))
  have hu (a : X.A) : u.hom (f.toPull (X.A ⧸ I) (Submodule.Quotient.mk a)) = Submodule.Quotient.mk (f.ring a) := f.descLin_toPull ..
  have a : v ∘ₗ u.hom = .id := Map.Pull.ext f <| (Submodule.Quotient.mk_surjective _).forall.2 fun a => (congrArg v (hu a)).trans (e a)
  refine ⟨u, LinearMap.injective_of_comp_eq_id _ _ a, (Submodule.Quotient.mk_surjective _).forall.2 fun b =>
    ⟨b • f.toPull _ (Submodule.Quotient.mk 1), ?_⟩⟩
  rw [map_smul, hu, ← Submodule.Quotient.mk_smul, map_one, smul_eq_mul, mul_one]

variable [X.Projective] [Y.Projective]

namespace Covering.Hom
variable [C.Smooth] (q : D.Hom C)

theorem pull_sheaf_of_flatOn {c : X.Point → M} {x : X.Point} (h : x ∈ C.dom ρ c) (fl : q.FlatOn {y | x ≤ q.pt y}) :
    q.pull (C.of ρ c x.sheaf) = D.of ρ (c ∘ q.pt) (Y.O.quot (x.ideal.map q.ring)) := by
  have o := x.over.on_dom h
  have := q.pull_sub_mem_below (j := 0) o ((RightExact.acyclic_of_injOn (T := q.rightExact) fl _).mono fun _ m => x.over.on.supp m.1)
  rw [below_zero, Submodule.mem_bot, sub_eq_zero] at this
  obtain ⟨u, b⟩ := Blow.exists_bijective q.toMap x.ideal
  exact this.trans ((D.isAdditive_of ρ _).of_bijective ((q.finOn_tor o).each 0) u b)

theorem mem_of_conical (fl : q.FlatOn .univ) (co : q.Conical) {H : Submodule ℂ (D.Test ρ)} (h : ∀ t, q.pull t ∈ H)
    (tw : ∀ g, ∀ t ∈ H, twist g t ∈ H) (t) : t ∈ H := by
  suffices ∀ x ∈ C.Z, ∀ y, q.pt y = x → ∀ m, D.gen ρ y m ∈ H from mem_of_gen (fun y z => this _ (q.mem_Z.1 z) y rfl) t
  intro x z y e m
  induction x using WellFoundedGT.induction generalizing y m with | _ x ih
  obtain ⟨o, _, _, le⟩ := co x
  let i := D.hom (Y.cutMap (x.ideal.map q.ring))
  let c := C.spread ρ x m ∘ q.pt
  have above (w) : x ≤ q.pt (i.pt w) := q.le_pt.2 (Ideal.mk_ker.ge.trans (Map.Onto.ker_le i.toMap w))
  have dom (w) : w ∈ (D.comap i.toMap).dom ρ (c ∘ i.pt) := i.preimage_dom (q.preimage_dom (isUpperSet_dom (above w) (mem_dom_spread z m)))
  have sheaf (w : Point _) : i.push ((D.comap i.toMap).of ρ (c ∘ i.pt) w.sheaf) = D.gen ρ (i.pt w) (c (i.pt w)) := by
    rw [of_sheaf (dom w), push_gen]; rfl
  have all (V : Mod _) [Module.Finite (Y.cut (x.ideal.map q.ring)).A V] : V.IsCoherentSupportedIn ((D.comap i.toMap).dom ρ (c ∘ i.pt)) :=
    .of_finite fun w _ => dom w
  have twists (V : Mod _) [Module.Finite (Y.cut (x.ideal.map q.ring)).A V] (h : i.push ((D.comap i.toMap).of ρ (c ∘ i.pt) V) ∈ H) (g : Y.G) :
      i.push ((D.comap i.toMap).of ρ (c ∘ i.pt) (V.twist (i.deg g))) ∈ H := by
    rw [← twist_of (all V), push_twist]; exact tw g _ h
  obtain ⟨w, rfl⟩ := Map.Onto.exists_pt i.toMap (x := y) (Ideal.mk_ker.le.trans (q.le_pt.1 e.ge))
  suffices i.push ((D.comap i.toMap).of ρ (c ∘ i.pt) w.sheaf) ∈ H by rwa [sheaf, show c (i.pt w) = m by simp only [c, comp_apply, e, spread_self z]] at this
  refine (((isAdditive_of _ ρ _).mono fun w _ => dom w).map i.push).mem_of_regular o H.toAddSubgroup (twists _ ?_) (fun w n => twists _ ?_) w.sheaf
  · rw [i.push_of_bijective (all (O _)) (N := Y.O.quot (x.ideal.map q.ring)) ⟨⟨id, fun _ _ => rfl⟩, by rintro a ⟨b⟩; rfl⟩ bijective_id fun _ _ => id,
      ← q.pull_sheaf_of_flatOn (mem_dom_spread z m) (fl.mono (Set.subset_univ _))]
    exact h _
  · rw [sheaf]
    exact ih _ ((above w).lt_of_ne' fun e => n (le w e)) (mem_Z_of_le z (above w)) _ rfl _

theorem mem_of_chern (fl : q.FlatOn .univ) (co : q.Conical) {H : Submodule ℂ (D.Test ρ)} (h : ∀ t, q.pull t ∈ H)
    (ch : ∀ g, ∀ t ∈ H, chern g t ∈ H) (t) : t ∈ H := by
  suffices ∀ j, (∀ t, t ∈ H ⊔ D.below ρ j) → t ∈ H from this _ (by rw [below_eq_top Y.dim.lt_succ_self]; simp)
  intro j all
  induction j with
  | zero => simpa using all t
  | succ j ih =>
    refine ih (q.mem_of_conical fl co (fun t => Submodule.mem_sup_left (h t)) fun g t m => ?_)
    obtain ⟨s, e⟩ := ((Module.End.isUnit_iff _).1 (isUnit_todd g)).2 (twist g t)
    have : twist g t = t + chern g s := by simp [chern, ← twist_todd, e, twist_twist]
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (all s)
    rw [this, map_add]
    exact add_mem m (Submodule.add_mem_sup (ch g a ha) (chern_mem_below g hb))

theorem below_le_of_conical {p : ℕ} [CharP k p] [hp : Fact p.Prime] [IsAlgClosed k] [X.Integral] [Y.Integral] [D.Smooth] (fl : q.FlatOn .univ)
    (co : q.Conical) {f : Y.G} (deg : ∀ g, ∃ a, ∃ n : ℤ, q.deg a + n • f = g) {e n : ℕ} (d : Y.dim = X.dim + e) {H : Submodule ℂ (D.Test ρ)}
    (h : ∀ i, ∀ a ∈ C.below ρ (i + n), (chern f ^ i : Module.End ℂ _) (q.pull a) ∈ H) : D.below ρ (e + n) ≤ H := by
  let S (j : ℕ) : Submodule ℂ (D.Test ρ) := .span ℂ {t | ∃ i l, l + i = j ∧ ∃ a ∈ C.codim ρ l, (chern f ^ i : Module.End ℂ _) (q.pull a) = t}
  have mem (i : ℕ) (a) : (chern f ^ i : Module.End ℂ _) (q.pull a) ∈ ⨆ j, S j := by
    refine (show ⊤ ≤ (⨆ j, S j).comap ((chern f ^ i) ∘ₗ q.pull) from ?_) Submodule.mem_top
    rw [← below_eq_top X.dim.lt_succ_self, below_eq_iSup]
    exact iSup₂_le fun l _ a m => le_iSup S _ (Submodule.subset_span ⟨i, l, rfl, a, m, rfl⟩)
  have top : ⨆ j, S j = ⊤ := Submodule.eq_top_iff'.2 <| q.mem_of_chern fl co (mem 0) fun g => by
    refine show ⨆ j, S j ≤ (⨆ j, S j).comap (chern g) from iSup_le fun j => Submodule.span_le.2 ?_
    rintro _ ⟨i, l, -, a, -, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← Module.End.mul_apply, (Commute.pow_right (LinearMap.ext (chern_comm g f)) i).eq]
    obtain ⟨b, n, rfl⟩ := deg g
    rw [Module.End.mul_apply, chern_add, chern_zsmul, LinearMap.add_apply, ← pull_chern, map_add, LinearMap.smul_apply, map_smul]
    exact add_mem (mem i _) (Submodule.smul_mem _ _ (mem (i + 1) a))
  have ind : iSupIndep (D.codim ρ (p := p)) := (Module.End.eigenspaces_iSupIndep _).comp (f := fun j : ℕ => (p ^ j : ℂ)) fun _ _ e =>
    Nat.pow_right_injective hp.out.two_le (Nat.cast_injective (R := ℂ) (by simpa using e))
  have : S = D.codim ρ := (ind.le_iff_eq_of_iSup_eq_top top).1 fun j => Submodule.span_le.2 <| by
    rintro _ ⟨i, l, rfl, a, m, rfl⟩
    induction i with
    | zero => exact q.pull_mem_codim m
    | succ i ih => rw [pow_succ']; exact chern_mem_codim f ih
  rw [below_eq_iSup, ← this]
  refine iSup₂_le fun j lt => Submodule.span_le.2 ?_
  rintro _ ⟨i, l, rfl, a, m, rfl⟩
  exact h i a ((below_eq_iSup _).ge (Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (by omega) m)))

end Covering.Hom
end RamanujanBound.Variety
