import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.ConstantChange
import Gln.GaussianModel.MaassForms.RichFields.IteratedUltraproduct
noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}

def Ground.Independent (F : S.Ground) (z : ℕ → P) : Prop := ∀ n, ∃ F', F.GroundLe F' ∧ F'.Generic (z n) ∧ ∀ m < n, F'.Rational (z m)

theorem Ground.Independent.anti {F F' : S.Ground} {z} (h : F'.Independent z) (l : F.GroundLe F') : F.Independent z :=
  fun n => (h n).imp fun _ => And.imp_left l.trans

theorem exists_power (l : Filter P) [l.NeBot] : ∃ 𝒰 : Ultrafilter (ℕ → P), ∀ n (s : (Fin n → P) → Set P), (∀ y, s y ∈ l) →
    ∀ᶠ x : ℕ → P in 𝒰, x n ∈ s (x ·) := by
  let f : Filter (ℕ → P) :=
    { sets := {t | ∃ s : ∀ n, (Fin n → P) → Set P, (∀ n y, s n y ∈ l) ∧ ∀ x : ℕ → P, (∀ n, x n ∈ s n (x ·)) → x ∈ t}
      univ_sets := ⟨fun _ _ => .univ, by simp⟩
      sets_of_superset := fun ⟨s, a, b⟩ h => ⟨s, a, fun x m => h (b x m)⟩
      inter_sets := fun ⟨_, a, b⟩ ⟨_, a', b'⟩ => ⟨_, fun n y => inter_mem (a n y) (a' n y), fun x m => ⟨b x (m · |>.1), b' x (m · |>.2)⟩⟩ }
  have : f.NeBot := forall_mem_nonempty_iff_neBot.1 fun t ⟨s, a, b⟩ => by
    choose c m using fun n y => nonempty_of_mem (a n y)
    exact ⟨Nat.strongRec fun n x => c n fun i => x i i.2, b _ fun n => by rw [Nat.strongRec_eq]; exact m ..⟩
  refine ⟨.of f, fun n s h => Ultrafilter.of_le f ⟨Function.update (fun _ _ => .univ) n s, fun k => ?_, fun x m => by simpa using m n⟩⟩
  obtain rfl | e := eq_or_ne k n <;> simp [*]

variable [IsRich Ω] (S)

theorem exists_independent : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (_ : IsRich Ω') (P' : Type) (_ : MulAction G P') (S' : Surface Ω' G P')
    (e : S.Ext S') (z : ℕ → P'), S'.frames = e.frame '' S.frames ∧ (e.ground S.ground).Independent z := by
  obtain ⟨𝒰, u⟩ := exists_power S.generic
  obtain ⟨S', e, emb, -, fr, K⟩ := S.exists_ultrapower₄ 𝒰
  refine ⟨_, _, _, inferInstance, _, _, S', e, fun n x => x n, fr, fun n => ?_⟩
  obtain ⟨j, hj⟩ := FieldUltraproduct.exists_reindex (𝒰 := 𝒰.map fun x (i : Fin n) => x i) (𝒱 := 𝒰) (fun _ => Ω) tendsto_map
  have l : (e.ground S.ground).const ≤ j.range := e.emb.range_le.2 fun _ _ X => ⟨udiag _ Ω X, trivial, by simpa [emb] using hj fun _ => X⟩
  have lim {I : Type} (T : Frame Ω G P) (x : I → P) (ψ) : HasLim fun i => T.K (x i) ψ := .of_on T.countable fun _ => T.on_K ..
  refine ⟨_, Ground.le_enlarge _ _ l j.rich_range, Ground.generic_iff.2 ?_, ?_⟩
  · rintro k U ψ _ f ⟨X, -, rfl⟩ y
    choose T m r using fun i => (f i).1
    obtain rfl := funext r
    obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
    have := HasLim.comp X fun (x : ℕ → P) (i : Fin n) => x i
    have t (y : (ℕ → P) → P) : Tendsto (fun x => exc (Frame.block T ψ (y x)) (X (x ·))) 𝒰
        (𝓝 (exc (Frame.block (fun i => e.frame (T i)) ψ y) (j (ulim _ X)))) := by
      simpa [hj, Frame.block, K] using tendsto_exc_ultralimit 𝒰 (fun x => pi fun i => (T i).K (y x) (ψ i)) fun x => X (x ·)
    refine le_of_forall_pos_le_add fun ε p => le_of_tendsto_of_tendsto (t y) ((t _).add_const ε) ?_
    refine (u n (fun a => {x | ∀ y, exc (Frame.block T ψ y) (X a) ≤ exc (Frame.block T ψ x) (X a) + ε}) fun a => ?_).mono fun x h => h _
    exact mem_iInf_of_mem k <| mem_iInf_of_mem T <| mem_iInf_of_mem ψ <| mem_iInf_of_mem (fun i => (e.fits_iff (m i)).1 (f i).2) <|
      mem_iInf_of_mem (X a) <| mem_iInf_of_mem ε <| mem_iInf_of_mem p (mem_principal_self _)
  · rintro m a _ ⟨T, -, rfl⟩ ψ
    exact ⟨ulim _ fun x => T.K (x ⟨m, a⟩) ψ, trivial, by simp [hj, K]⟩

theorem exists_var : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (_ : IsRich Ω') (P' : Type) (_ : MulAction G P') (S' : Surface Ω' G P')
    (e : S.Ext S') (v : S'.Var), v.const = e.emb.range ∧ v.frames = S'.frames ∧ S'.frames = e.frame '' S.frames := by
  obtain ⟨_, _, _, r, _, _, S', e, z, f, h⟩ := S.exists_independent
  obtain ⟨_, l, g, -⟩ := h 0
  exact ⟨_, _, _, r, _, _, S', e, ⟨_, _, g.anti l⟩, rfl, f.symm, f⟩

variable {S} in
theorem le_D_of_tendsto {T T' ψ} (f : S.Fits T ψ) (f' : S.Fits T' ψ) (d : Disjoint T.sites T'.sites) {X}
    (h : ∀ A B, InGraphs ψ A B → Tendsto (fun x => exc X (T.box T' x A B)) S.generic (𝓝 0)) : X ≤ T.D T' ψ := by
  obtain ⟨_, _, _, _, _, _, S', e, v, c, a, -⟩ := S.exists_var
  have m := a.ge (e.mem f.mem); have m' := a.ge (e.mem f'.mem); have x := c.ge (e.emb.range_self X)
  rw [← e.emb.le_iff, ← e.D_eq f.mem f'.mem d, v.le_D_iff m m' ((e.disjoint f.mem f'.mem).2 d) (e.fits f) (e.fits f') x]
  refine fun A B i => excess_eq_zero₂.1 (tendsto_nhds_unique ?_ (h A B i))
  have b : v.Values ((e.frame T).box (e.frame T') v.pt A B) ((e.frame T).box (e.frame T') · A B) :=
    ((v.values_K m A).inf (v.values_const (v.const_space m'))).sup ((v.values_const (v.const_space m)).inf (v.values_K m' B))
  exact ((v.tendsto_excess₂ (v.values_const x) b).comp e.tendsto_generic).congr (by simp [e.box_eq f.mem f'.mem])

end SteinbergRankThree.Surface
