import SquareFrame.Disk
namespace SF
theorem walk_pass : walk 15000 0 314159 = true := by native_decide
theorem middle : MidOK := mid_of_check walk_pass
end SF
