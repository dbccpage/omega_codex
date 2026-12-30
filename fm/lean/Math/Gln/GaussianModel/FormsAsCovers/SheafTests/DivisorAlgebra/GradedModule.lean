import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ReesAlgebra

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes RamanujanBound RamanujanBound.Axes RamanujanBound.Free Finset CategoryTheory

def ExactOn {C M σ : Type} [CommRing C] [AddCommGroup M] [Module C M] [LinearOrder σ] (x : σ → C) (X : C) (N : ℕ → Set M) : Prop := ∀ c e : Finset σ → M,
  (∀ T, c T ∈ N #T) → (∀ T, e T ∈ N #T) → Koszul.d x c = X • e → ∃ b f : _ → M, (∀ T, b T ∈ N #T) ∧ (∀ T, f T ∈ N #T) ∧ Koszul.d x b + X • f = c

theorem ExactOn.transfer {C C' M M' σ : Type} [CommRing C] [CommRing C'] [AddCommGroup M] [AddCommGroup M'] [Module C M] [Module C' M'] [LinearOrder σ] {x : σ → C}
    {y : σ → C'} {X N} (h : ExactOn (M := M) x X N) (Γ : ℕ → AddSubgroup (M × M')) (mem : ∀ j a, a ∈ N j ↔ ∃ b, (a, b) ∈ Γ j)
    (zero : ∀ j a b, (a, b) ∈ Γ j → (b = 0 ↔ ∃ e ∈ N j, X • e = a)) (smul : ∀ i j a b, (a, b) ∈ Γ j → (x i • a, y i • b) ∈ Γ (j + 1)) {c : Finset σ → M'}
    (m : ∀ T, ∃ a, (a, c T) ∈ Γ #T) (z : Koszul.d y c = 0) : ∃ b, Koszul.d y b = c := by
  have d {a : _ → M} {c : _ → M'} (m : ∀ T, (a T, c T) ∈ Γ #T) T : (Koszul.d x a T, Koszul.d y c T) ∈ Γ #T := by
    rw [Koszul.d_apply, Koszul.d_apply, prod_mk_sum]
    exact sum_mem fun i l => (Γ _).zsmul_mem (x := (_, _)) (card_erase_add_one l ▸ smul i _ _ _ (m _)) _
  choose a m using m
  choose e me w using fun T => (zero _ _ _ (d m T)).1 (congrFun z T)
  obtain ⟨b, f, mb, mf, rfl⟩ := h a e (fun T => (mem ..).2 ⟨_, m T⟩) me (funext w).symm
  choose b' k using fun T => (mem ..).1 (mb T)
  exact ⟨b', funext fun T => (sub_eq_zero.1 ((zero _ (_ - _) (_ - _) (sub_mem (m T) (d k T))).2 ⟨_, mf T, by simp⟩)).symm⟩

namespace Filtration
variable {P A : Type} [Ring A] {Y : Space P} {d : ℕ} (F : Filtration Y d A) (R M : Type) [Ring R] [AddCommGroup M] [Module R M] [Module A M] [SMulCommClass A R M]

structure Mod where
  N : (P → ℝ) → Submodule R M
  smul {D D' s v} : s ∈ F.sec D → v ∈ N D' → s • v ∈ N (D + D')
  exact {L Q x} : F.IsChart L x → Q ∈ Y.Convex → ExactOn x F.X fun j => (N (Q + j • L) : Set M)

namespace Mod
variable {F R M} (W : F.Mod R M) {H : Y.Convex} {a b g : Y.under H} {s : A}

def multiples (D : P → ℝ) : Submodule R (W.N D) := ((W.N D).map (DistribSMul.toLinearMap R M F.X.1)).comap (W.N D).subtype

abbrev Part (D : P → ℝ) : Type := W.N D ⧸ W.multiples D

omit [SMulCommClass A R M] in
theorem smul_mem (h : s ∈ F.sec ↑(b - a)) (v : W.N a) : s • v.1 ∈ W.N b := by simpa using W.smul h v.2

theorem exists_act {z} (h : z ∈ F.deg H (b - a)) : ∃ f : W.Part a →ₗ[R] W.Part b, ∀ s m, F.of (b - a) s = z → ∀ v,
    f (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨s • v.1, W.smul_mem m v⟩ := by
  obtain ⟨t, k, rfl⟩ := exists_of h
  refine ⟨Submodule.mapQ _ _ ((DistribSMul.toLinearMap R M t).restrict fun v m => W.smul_mem k ⟨v, m⟩) fun v ⟨w, m, e⟩ => ⟨_, W.smul_mem k ⟨w, m⟩, ?_⟩, fun s m e v => ?_⟩
  · exact (smul_comm F.X t w).trans (congrArg (t • ·) e)
  obtain ⟨u, n, q⟩ := exists_X (sub_mem k m) (add_eq_right.1 ((of_add (sub_mem k m) m).symm.trans (by rw [sub_add_cancel, e])))
  exact (Submodule.Quotient.eq _).2 ⟨_, W.smul_mem n v, show F.X.1 • u • v.1 = t • v.1 - s • v.1 by rw [← sub_smul, q, smul_smul]; rfl⟩

variable (H) in
abbrev graded : GrMod (F.deg H) (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (W.Part a)) (fun _ _ _ h => ModuleCat.ofHom (W.exists_act h).choose)
    (fun a b x y p q => ModuleCat.hom_ext <| Submodule.quot_hom_ext _ _ _ fun v => by
      obtain ⟨⟨s, m, rfl⟩, t, k, rfl⟩ := And.intro (exists_of p) (exists_of q)
      refine ((W.exists_act (add_mem p q)).choose_spec _ (add_mem m k) (of_add m k) v).trans (.trans ?_
        (congrArg₂ (· + ·) ((W.exists_act p).choose_spec s m rfl v) ((W.exists_act q).choose_spec t k rfl v)).symm)
      exact congrArg Submodule.Quotient.mk (Subtype.ext (add_smul ..)))
    (fun a p => ModuleCat.hom_ext <| Submodule.quot_hom_ext _ _ _ fun v => ((W.exists_act p).choose_spec 1 (F.one (by simp)) (by rw [sub_self, of_one]) v).trans
      (congrArg Submodule.Quotient.mk (Subtype.ext (one_smul ..))))
    fun a b c x y p q r => ModuleCat.hom_ext <| Submodule.quot_hom_ext _ _ _ fun v => by
      obtain ⟨⟨s, m, rfl⟩, t, k, rfl⟩ := And.intro (exists_of p) (exists_of q)
      refine ((W.exists_act r).choose_spec (t * s) (by simpa using F.mul k m) (of_mul k m (by simp)) v).trans (.trans ?_
        ((congrArg _ ((W.exists_act p).choose_spec s m rfl v)).trans ((W.exists_act q).choose_spec t k rfl _)).symm)
      exact congrArg Submodule.Quotient.mk (Subtype.ext (mul_smul ..))

theorem graded_act (h : s ∈ F.sec g) (e : b - a = g) (v : W.N a) :
    (W.graded H).act a b (F.of g s) (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨s • v.1, W.smul_mem (e ▸ h) v⟩ := by
  subst e; rw [GrMod.mk'_act (of_mem ..)]; exact (W.exists_act (of_mem ..)).choose_spec s h rfl v

theorem good (h : g.1 ∈ Y.Convex) : ∀ n : ℕ, (F.axes H).Good (W.graded H) (g + n • (F.axes H).h) := by
  obtain ⟨V, ⟨E⟩⟩ : ∃ V, Nonempty ((affine (F.axes H)).Elements (fun n : ℤ => g + n • (F.axes H).h) (W.graded H) V) := ⟨_, ⟨rayElements _ (W.graded H) g (𝟭 _)⟩⟩
  obtain ⟨x, ch, mx, e⟩ := (F.exists_params (g' := Y.polar H) H.2).choose_spec.2.1
  refine (good_iff_koszul E).2 fun n _ c m z => ?_
  let D (j : ℕ) := g + (n + j : ℤ) • (F.axes H).h
  have ex : ExactOn x F.X fun j => (W.N (D j) : Set M) := by
    convert W.exact ch (add_mem h (nsmul_mem H.2 n)) using 4 with j
    change g.1 + (n + j : ℤ) • H.1 = _ + j • H.1; module
  refine ex.transfer (fun j => ((W.N (D j)).subtype.toAddMonoidHom.prod ((E.of (n + j : ℤ)).comp (W.multiples (D j)).mkQ.toAddMonoidHom)).range)
    (fun j a => ⟨fun m => ⟨_, ⟨a, m⟩, rfl⟩, by rintro ⟨_, v, ⟨⟩⟩; exact v.2⟩) ?_ ?_ (fun T => ?_) z
  · rintro j _ _ ⟨v, ⟨⟩⟩; exact E.of_eq_zero.trans (Submodule.Quotient.mk_eq_zero _)
  · rintro i j _ _ ⟨v, ⟨⟩⟩
    have w : D (j + 1) - D j = Y.polar H := by simp only [D]; change _ = (F.axes H).h; module
    have k : (coords 0 d).val i ∈ (Sp 0 d).deg (n + (j + 1 : ℕ) - (n + j) : ℤ) := (show (1 : ℤ) = n + (j + 1 : ℕ) - (n + j) by omega) ▸ (coords 0 d).mem i
    refine ⟨⟨_, W.smul_mem (w ▸ mx i) v⟩, Prod.ext rfl (.trans (congrArg (E.of _) ?_) (E.of_act k (Submodule.Quotient.mk v)))⟩
    rw [affine_coords, show (F.axes H).x i = _ from e i]
    exact (W.graded_act (mx i) w v).symm
  · obtain ⟨⟨v⟩, e⟩ := (E.mem_deg (g := (n + #T : ℤ)) (m := c T)).1 (V.mem_of_eq (m.mem T) (show (n + ∑ _ ∈ T, 1 : ℤ) = _ by simp))
    exact ⟨_, v, Prod.ext rfl e⟩

end Mod
end Filtration
end FormsAsCovers.Tests
