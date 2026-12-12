import Smooth
open Bridge

#guard unitTest [2,3] (-9/8)
#guard !(unitTest [2,3] (5/8))
#guard !(unitTest [2,3] 0)
#guard !(unitTest [2,3] (1/5))
#guard termTest (unitTest [2]) 3 [1,1,-2]
#guard !(termTest (unitTest [2]) 4 [1,-1,2,-2])
#guard !(termTest (unitTest [2]) 3 [1,1,1])
#guard graphTest (unitTest [2]) 3 [1,1,2]
#guard !(graphTest (unitTest [2]) 3 [1,1,1])
#guard !(graphTest (unitTest [2]) 3 [1,1,2,2])
#guard (arcs 7).length == 21
#guard (arcs 8).length == 33

#guard (arcs 3).length == 3
#guard (arcs 4).length == 6
#guard (arcs 5).length == 9
#guard graphTest (unitTest [2,3]) 4 [1,1,1,2,2,4]
#guard !(graphTest (unitTest [2,3]) 4 [1,1,1,2,2,3])
#guard !(graphTest (unitTest [2,3]) 4 [1,1,1,1,1,3])
